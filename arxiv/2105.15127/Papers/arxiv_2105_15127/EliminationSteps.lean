module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Kumar Patel, Prashant Tiwari,
   "Diophantine Equation with Balancing-like Sequences Associated to the Pillai-Tijdeman-type
   Problem", arXiv:2105.15127, https://arxiv.org/abs/2105.15127. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15127.CoeffBound

/-!
# Inductive Binet and Galois-Norm Elimination Steps for `arXiv:2105.15127`

This module formalizes, under standard Lean axioms, the six inductive elimination steps in
Section 2 (Proof of Theorem 1.2, Equations `\label{eqn9}`–`\label{eq*}`) of
Patel and Tiwari (`arXiv:2105.15127`).

## Main declarations

* `Papers.arxiv_2105_15127.gap_m1_m2_bound`: Step 1 bound $\gamma(A)^{m_1 - m_2} \le 11 Y$ and
  $m_1 - m_2 \le \log(11 Y) / \log \psi$ (Equations `\label{eqn9}`–`\label{eqn10}`).
* `Papers.arxiv_2105_15127.step_m2_m3`: Step 2 dichotomy bounding either $m_2$ sporadically
  or $m_2 - m_3 \le 2 \log(8 Y) / \log \psi$ (Equation `\label{eqn15}`).
* `Papers.arxiv_2105_15127.step_m3_m4`: Step 3 trichotomy isolating vanishing of the leading
  3-term $\gamma(A)$-sum $A_1 \gamma(A)^{m_1 - m_3} + A_2 \gamma(A)^{m_2 - m_3} + A_3 = 0$,
  early sporadic bounds, or $m_3 - m_4 \le 2 \log(6 Y) / \log \psi$ (Equation `\label{kk}`).
* `Papers.arxiv_2105_15127.step_m4_m5`: Step 4 trichotomy isolating vanishing of the leading
  4-term $\gamma(A)$-sum
  $A_1 \gamma(A)^{m_1 - m_4} + A_2 \gamma(A)^{m_2 - m_4} + A_3 \gamma(A)^{m_3 - m_4} + A_4 = 0$,
  early sporadic bounds, or $m_4 - m_5 \le \log(32 Y^2) / \log \psi$ (Equation `\label{eqn18}`).
* `Papers.arxiv_2105_15127.step_m5_m6`: Step 5 trichotomy isolating vanishing of the leading
  5-term $\gamma(A)$-sum
  $A_1 \gamma(A)^{m_1 - m_5} + \dots + A_5 = 0$, early sporadic bounds, or
  $m_5 - m_6 \le \log(20 Y^2) / \log \psi$ (Equation `\label{eqn21}`).
* `Papers.arxiv_2105_15127.step_m6_final`: Step 6 dichotomy isolating vanishing of the full
  6-term $\gamma(A)$-sum
  $A_1 \gamma(A)^{m_1 - m_6} + \dots + A_6 = 0$ or the final sporadic bound
  $\gamma(A)^{m_6} \le 6 Y$.

## Source correspondence

* `main.tex` (`arXiv:2105.15127`):
  Section 2, Proof of Theorem 1.2 (`\label{th:1}`, lines 211–447,
  Equations `\label{eqn9}`–`\label{eq*}`).
-/

public section

namespace Papers.arxiv_2105_15127

open Int Real PaperLib.Int PaperLib.Real

/-! ### Private Binet and elimination helpers -/

private lemma abs_mul_binet_diff_le {A c : ℤ} (hA : 3 ≤ A) {n m : ℕ} (hnm : n ≤ m)
    {Y : ℝ} (hY : 0 < Y) (hc : |(c : ℝ)| ≤ Y) :
    |(c : ℝ) * (balancingRoot A ^ n - balancingConj A ^ n)| ≤ 2 * Y * balancingRoot A ^ m := by
  have hγ_gt1 : 1 < balancingRoot A := one_lt_balancingRoot hA
  have hδ_pos : 0 < balancingConj A := balancingConj_pos hA
  have hδ_lt1 : balancingConj A < 1 := balancingConj_lt_one hA
  have hdiff_abs : |balancingRoot A ^ n - balancingConj A ^ n| ≤ 2 * balancingRoot A ^ m := by
    have h1 : |balancingRoot A ^ n - balancingConj A ^ n| ≤
        |balancingRoot A ^ n| + |balancingConj A ^ n| := abs_sub _ _
    have hγn : |balancingRoot A ^ n| ≤ balancingRoot A ^ m := by
      rw [abs_of_pos (pow_pos (balancingRoot_pos hA) n)]
      exact pow_le_pow_right₀ hγ_gt1.le hnm
    have hδn : |balancingConj A ^ n| ≤ balancingRoot A ^ m := by
      rw [abs_of_pos (pow_pos hδ_pos n)]
      exact (pow_le_one₀ hδ_pos.le hδ_lt1.le).trans (one_le_pow₀ hγ_gt1.le)
    linarith
  rw [abs_mul]
  calc |(c : ℝ)| * |balancingRoot A ^ n - balancingConj A ^ n|
      ≤ Y * (2 * balancingRoot A ^ m) :=
        mul_le_mul hc hdiff_abs (abs_nonneg _) hY.le
    _ = 2 * Y * balancingRoot A ^ m := by ring

private lemma six_term_binet_sum_zero {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (heq : A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ + A₃ * balancingLikeSeq A m₃ +
      A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0) :
    (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
      (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
      (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
      (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
      (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) +
      (A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆) = 0 := by
  have h1 :
      Real.sqrt ((A : ℝ) ^ 2 - 4) *
        (((A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
          A₃ * balancingLikeSeq A m₃ + A₄ * balancingLikeSeq A m₄ +
          A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ : ℤ) : ℝ)) = 0 := by
    rw [heq, Int.cast_zero, mul_zero]
  push_cast at h1
  have hb (c : ℤ) (n : ℕ) :
      Real.sqrt ((A : ℝ) ^ 2 - 4) * ((c : ℝ) * (balancingLikeSeq A n : ℝ)) =
        (c : ℝ) * (balancingRoot A ^ n - balancingConj A ^ n) := by
    rw [← mul_left_comm, sqrt_mul_cast_balancingLikeSeq (by omega) n]
  linear_combination h1 - hb A₁ m₁ - hb A₂ m₂ - hb A₃ m₃ - hb A₄ m₄ - hb A₅ m₅ - hb A₆ m₆

private lemma shift_factor_identity {r m : ℕ} (hmr : m ≤ r) (A : ℤ) :
    balancingRoot A ^ r - balancingConj A ^ r =
      balancingRoot A ^ m * balancingRoot A ^ (r - m) - balancingConj A ^ r := by
  rw [← pow_add, Nat.add_sub_cancel' hmr]

private lemma conj_pow_eq_conj_mul_pow {r m : ℕ} (hmr : m ≤ r) (A : ℤ) :
    balancingConj A ^ r = balancingConj A ^ m * balancingConj A ^ (r - m) := by
  rw [← pow_add, Nat.add_sub_cancel' hmr]

private lemma inv_step_trichotomy {k : ℕ} (hk : 1 ≤ k)
    {Sγ Tinv Y γm γnext : ℝ} (hY : 0 < Y) (hγm : 0 < γm) (hγnext : 0 < γnext)
    (hS_lower : 1 / ((k : ℝ) * Y) ≤ |Sγ|)
    (hT_upper : |Tinv| ≤ (k : ℝ) * Y / γm)
    (h_tail : |γm * Sγ - Tinv| ≤ (2 * (6 - (k : ℝ))) * Y * γnext) :
    γm ^ 2 ≤ 2 * (k : ℝ) ^ 2 * Y ^ 2 ∨
      γm / γnext ≤ 4 * (k : ℝ) * (6 - (k : ℝ)) * Y ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkY_pos : 0 < (k : ℝ) * Y := mul_pos hk_pos hY
  have h_lower : γm / ((k : ℝ) * Y) - (k : ℝ) * Y / γm ≤ |γm * Sγ - Tinv| := by
    have htri : |γm * Sγ| - |Tinv| ≤ |γm * Sγ - Tinv| := abs_sub_abs_le_abs_sub _ _
    have hprod : γm / ((k : ℝ) * Y) ≤ |γm * Sγ| := by
      rw [abs_mul, abs_of_pos hγm, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hS_lower hγm.le
    linarith
  have h_chain : γm / ((k : ℝ) * Y) - (k : ℝ) * Y / γm ≤ (2 * (6 - (k : ℝ))) * Y * γnext :=
    h_lower.trans h_tail
  have hhalf : γm / ((k : ℝ) * Y) = 2 * (γm / (2 * (k : ℝ) * Y)) := by ring
  by_cases hbranch : γm / ((k : ℝ) * Y) - (k : ℝ) * Y / γm ≤ γm / (2 * (k : ℝ) * Y)
  · left
    have h1 : γm / (2 * (k : ℝ) * Y) ≤ (k : ℝ) * Y / γm := by linarith
    have h2 : γm * γm ≤ (k : ℝ) * Y * (2 * (k : ℝ) * Y) :=
      (div_le_div_iff₀ (by positivity) hγm).mp h1
    nlinarith [sq γm, sq (k : ℝ), sq Y]
  · right
    push Not at hbranch
    have h1 : γm / (2 * (k : ℝ) * Y) ≤ (2 * (6 - (k : ℝ))) * Y * γnext := by linarith
    have h2 : γm ≤ (2 * (6 - (k : ℝ))) * Y * γnext * (2 * (k : ℝ) * Y) :=
      (div_le_iff₀ (by positivity)).mp h1
    rw [div_le_iff₀ hγnext]
    nlinarith [sq Y]

private lemma pow_sq_le_const_sq_imp_pow_le {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} {C Y : ℝ}
    (hC : 0 ≤ C) (hY : 0 ≤ Y) (hsq : (γ ^ m) ^ 2 ≤ (C * Y) ^ 2) :
    γ ^ m ≤ C * Y := by
  have h1 : |γ ^ m| ≤ |C * Y| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (pow_nonneg hγ m), abs_of_nonneg (mul_nonneg hC hY)] at h1

/-! ### Step-by-step elimination (Section 2, Proof of Theorem 1.2) -/

/-- **Step 1 (Equations `\label{eqn9}`–`\label{eqn10}`)**: For a sorted six-term equation with
$A \ge 3$ and $|A_i| \le Y$ ($Y \ge 1$), $\gamma(A)^{m_1 - m_2} \le 11 Y$ and
$m_1 - m_2 \le \log(11 Y) / \log \psi$. -/
theorem gap_m1_m2_bound {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hc₁ : |(A₁ : ℝ)| ≤ Y) (hc₂ : |(A₂ : ℝ)| ≤ Y) (hc₃ : |(A₃ : ℝ)| ≤ Y)
    (hc₄ : |(A₄ : ℝ)| ≤ Y) (hc₅ : |(A₅ : ℝ)| ≤ Y) (hc₆ : |(A₆ : ℝ)| ≤ Y) :
    balancingRoot A ^ (m₁ - m₂) ≤ 11 * Y ∧
      ((m₁ - m₂ : ℕ) : ℝ) ≤ Real.log (11 * Y) / Real.log minBalancingRoot := by
  obtain ⟨hm65, hm54, hm43, hm32, hm21, hA₁, heq⟩ := hsol
  have hY_pos : 0 < Y := by linarith
  have hγ_gt1 : 1 < balancingRoot A := one_lt_balancingRoot hA
  have hγ_pos : 0 < balancingRoot A := balancingRoot_pos hA
  have hδ_pos : 0 < balancingConj A := balancingConj_pos hA
  have hδ_lt1 : balancingConj A < 1 := balancingConj_lt_one hA
  have hbinet := six_term_binet_sum_zero hA heq
  have hlead :
      (A₁ : ℝ) * balancingRoot A ^ m₁ =
        (A₁ : ℝ) * balancingConj A ^ m₁ -
          ((A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
            (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
            (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
            (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) +
            (A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆)) := by
    linear_combination hbinet
  have hA₁_ge1 : (1 : ℝ) ≤ |(A₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hA₁
  have hlhs : balancingRoot A ^ m₁ ≤ |(A₁ : ℝ) * balancingRoot A ^ m₁| := by
    rw [abs_mul, abs_of_pos (pow_pos hγ_pos m₁)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA₁_ge1 (pow_nonneg hγ_pos.le m₁)
  have ht2 := abs_mul_binet_diff_le hA (le_rfl : m₂ ≤ m₂) hY_pos hc₂
  have ht3 := abs_mul_binet_diff_le hA hm32 hY_pos hc₃
  have ht4 := abs_mul_binet_diff_le hA (hm43.trans hm32) hY_pos hc₄
  have ht5 := abs_mul_binet_diff_le hA (hm54.trans (hm43.trans hm32)) hY_pos hc₅
  have ht6 := abs_mul_binet_diff_le hA (hm65.trans (hm54.trans (hm43.trans hm32))) hY_pos hc₆
  have hconj : |(A₁ : ℝ) * balancingConj A ^ m₁| ≤ Y * balancingRoot A ^ m₂ := by
    rw [abs_mul, abs_of_pos (pow_pos hδ_pos m₁)]
    have hδ1 : balancingConj A ^ m₁ ≤ balancingRoot A ^ m₂ :=
      (pow_le_one₀ hδ_pos.le hδ_lt1.le).trans (one_le_pow₀ hγ_gt1.le)
    exact mul_le_mul hc₁ hδ1 (pow_nonneg hδ_pos.le m₁) hY_pos.le
  have habs_rhs :
      |(A₁ : ℝ) * balancingRoot A ^ m₁| ≤ 11 * Y * balancingRoot A ^ m₂ := by
    rw [hlead]
    have htri1 := abs_sub ((A₁ : ℝ) * balancingConj A ^ m₁)
      ((A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
        (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
        (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
        (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) +
        (A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆))
    have htri2 := abs_add_le
      ((A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
        (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
        (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
        (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅))
      ((A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆))
    have htri3 := abs_add_le
      ((A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
        (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
        (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄))
      ((A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅))
    have htri4 := abs_add_le
      ((A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
        (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃))
      ((A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄))
    have htri5 := abs_add_le
      ((A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂))
      ((A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃))
    linarith
  have hsplit : balancingRoot A ^ m₁ =
      balancingRoot A ^ (m₁ - m₂) * balancingRoot A ^ m₂ := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hle : balancingRoot A ^ (m₁ - m₂) * balancingRoot A ^ m₂ ≤
      (11 * Y) * balancingRoot A ^ m₂ := by
    rw [← hsplit]; exact hlhs.trans habs_rhs
  have hgap : balancingRoot A ^ (m₁ - m₂) ≤ 11 * Y :=
    le_of_mul_le_mul_right hle (pow_pos hγ_pos m₂)
  exact ⟨hgap, natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₁ - m₂) hgap⟩

/-- **Step 2 (Equations `\label{eqn11}`–`\label{eqn15}`)**: Either $\gamma(A)^{m_2} \le 3 Y$
(yielding the early sporadic bounds `\label{eqn13}`–`\label{eqn14}`) or
$\gamma(A)^{m_2 - m_3} \le 64 Y^2$. -/
theorem step_m2_m3 {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hc₁ : |(A₁ : ℝ)| ≤ Y) (hc₂ : |(A₂ : ℝ)| ≤ Y) (hc₃ : |(A₃ : ℝ)| ≤ Y)
    (hc₄ : |(A₄ : ℝ)| ≤ Y) (hc₅ : |(A₅ : ℝ)| ≤ Y) (hc₆ : |(A₆ : ℝ)| ≤ Y) :
    balancingRoot A ^ m₂ ≤ 3 * Y ∨ balancingRoot A ^ (m₂ - m₃) ≤ 64 * Y ^ 2 := by
  obtain ⟨hm65, hm54, hm43, hm32, hm21, hA₁, heq⟩ := hsol
  have hY_pos : 0 < Y := by linarith
  have hγ_pos : 0 < balancingRoot A := balancingRoot_pos hA
  let c : Fin 2 → ℤ := ![A₁, A₂]
  let e : Fin 2 → ℕ := ![m₁ - m₂, 0]
  let Sγ : ℝ := ∑ r : Fin 2, (c r : ℝ) * balancingRoot A ^ e r
  let Sδ : ℝ := ∑ r : Fin 2, (c r : ℝ) * balancingConj A ^ e r
  let Tinv : ℝ := balancingConj A ^ m₂ * Sδ
  have hSγ_eq : Sγ = (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₂) + (A₂ : ℝ) := by
    simp [Sγ, c, e, Fin.sum_univ_two]
  have hSγ_ne : Sγ ≠ 0 := by
    rw [hSγ_eq]
    exact mul_balancingRoot_pow_add_ne_zero hA (by omega : 1 ≤ m₁ - m₂) hA₁
  have hc_bound : ∀ r : Fin 2, |(c r : ℝ)| ≤ Y := by
    intro r; fin_cases r <;> simp [c, hc₁, hc₂]
  have hS_lower : 1 / ((2 : ℕ) * Y) ≤ |Sγ| :=
    inv_mul_le_abs_sum_balancingRoot_pow hA (by omega : 1 ≤ 2) hY_pos hc_bound hSγ_ne
  have hT_upper : |Tinv| ≤ (2 : ℕ) * Y / balancingRoot A ^ m₂ := by
    dsimp only [Tinv]
    rw [abs_mul, abs_of_pos (pow_pos (balancingConj_pos hA) m₂),
      balancingConj_pow_eq_inv (by omega), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (abs_sum_balancingConj_pow_le hA hY_pos.le hc_bound e) (pow_nonneg hγ_pos.le m₂)
  have hbinet := six_term_binet_sum_zero hA heq
  have hdecomp :
      (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
        (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) =
      balancingRoot A ^ m₂ * Sγ - Tinv := by
    have h1 := shift_factor_identity (by omega : m₂ ≤ m₁) A
    have h2 := conj_pow_eq_conj_mul_pow (by omega : m₂ ≤ m₁) A
    simp only [Tinv, Sδ, Sγ, c, e, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_zero, mul_one]
    linear_combination (A₁ : ℝ) * h1 - (A₁ : ℝ) * h2
  have htail :
      |balancingRoot A ^ m₂ * Sγ - Tinv| ≤ (2 * (6 - (2 : ℕ))) * Y * balancingRoot A ^ m₃ := by
    rw [← hdecomp]
    have hneg :
        (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
          (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) =
        -((A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
          (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
          (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) +
          (A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆)) := by
      linear_combination hbinet
    rw [hneg, abs_neg]
    have ht3 := abs_mul_binet_diff_le hA (le_rfl : m₃ ≤ m₃) hY_pos hc₃
    have ht4 := abs_mul_binet_diff_le hA hm43 hY_pos hc₄
    have ht5 := abs_mul_binet_diff_le hA (hm54.trans hm43) hY_pos hc₅
    have ht6 := abs_mul_binet_diff_le hA (hm65.trans (hm54.trans hm43)) hY_pos hc₆
    have htri1 := abs_add_le
      ((A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
        (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
        (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅))
      ((A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆))
    have htri2 := abs_add_le
      ((A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
        (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄))
      ((A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅))
    have htri3 := abs_add_le
      ((A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃))
      ((A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄))
    norm_num
    linarith
  rcases inv_step_trichotomy (by omega : 1 ≤ 2) hY_pos (pow_pos hγ_pos m₂)
      (pow_pos hγ_pos m₃) hS_lower hT_upper htail with hsq | hgap
  · left
    norm_num at hsq
    exact pow_sq_le_const_sq_imp_pow_le hγ_pos.le (by norm_num) hY_pos.le
      (by nlinarith [sq (balancingRoot A ^ m₂), sq Y])
  · right
    have hsplit : balancingRoot A ^ m₂ =
        balancingRoot A ^ (m₂ - m₃) * balancingRoot A ^ m₃ := by
      rw [← pow_add, Nat.sub_add_cancel hm32]
    rw [hsplit, mul_div_cancel_right₀ _ (pow_pos hγ_pos m₃).ne'] at hgap
    norm_num at hgap
    nlinarith [sq Y]

/-- **Step 3 (Equations `\label{eqn16}`–`\label{kk}`)**: Either
$A_1 \gamma^{m_1 - m_3} + A_2 \gamma^{m_2 - m_3} + A_3 = 0$, or $\gamma(A)^{m_3} \le 5 Y$,
or $\gamma(A)^{m_3 - m_4} \le 36 Y^2$. -/
theorem step_m3_m4 {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hc₁ : |(A₁ : ℝ)| ≤ Y) (hc₂ : |(A₂ : ℝ)| ≤ Y) (hc₃ : |(A₃ : ℝ)| ≤ Y)
    (hc₄ : |(A₄ : ℝ)| ≤ Y) (hc₅ : |(A₅ : ℝ)| ≤ Y) (hc₆ : |(A₆ : ℝ)| ≤ Y) :
    (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₃) +
        (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₃) + (A₃ : ℝ) = 0 ∨
      balancingRoot A ^ m₃ ≤ 5 * Y ∨
      balancingRoot A ^ (m₃ - m₄) ≤ 36 * Y ^ 2 := by
  obtain ⟨hm65, hm54, hm43, hm32, hm21, hA₁, heq⟩ := hsol
  have hY_pos : 0 < Y := by linarith
  have hγ_pos : 0 < balancingRoot A := balancingRoot_pos hA
  let c : Fin 3 → ℤ := ![A₁, A₂, A₃]
  let e : Fin 3 → ℕ := ![m₁ - m₃, m₂ - m₃, 0]
  let Sγ : ℝ := ∑ r : Fin 3, (c r : ℝ) * balancingRoot A ^ e r
  let Sδ : ℝ := ∑ r : Fin 3, (c r : ℝ) * balancingConj A ^ e r
  let Tinv : ℝ := balancingConj A ^ m₃ * Sδ
  have hSγ_eq :
      Sγ = (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₃) +
        (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₃) + (A₃ : ℝ) := by
    simp [Sγ, c, e, Fin.sum_univ_three]
  by_cases hSγ0 : Sγ = 0
  · left; rwa [← hSγ_eq]
  · right
    have hc_bound : ∀ r : Fin 3, |(c r : ℝ)| ≤ Y := by
      intro r; fin_cases r <;> simp [c, hc₁, hc₂, hc₃]
    have hS_lower : 1 / ((3 : ℕ) * Y) ≤ |Sγ| :=
      inv_mul_le_abs_sum_balancingRoot_pow hA (by omega : 1 ≤ 3) hY_pos hc_bound hSγ0
    have hT_upper : |Tinv| ≤ (3 : ℕ) * Y / balancingRoot A ^ m₃ := by
      dsimp only [Tinv]
      rw [abs_mul, abs_of_pos (pow_pos (balancingConj_pos hA) m₃),
        balancingConj_pow_eq_inv (by omega), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (abs_sum_balancingConj_pow_le hA hY_pos.le hc_bound e) (pow_nonneg hγ_pos.le m₃)
    have hbinet := six_term_binet_sum_zero hA heq
    have hdecomp :
        (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
          (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
          (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) =
        balancingRoot A ^ m₃ * Sγ - Tinv := by
      have h1 := shift_factor_identity (by omega : m₃ ≤ m₁) A
      have h2 := shift_factor_identity (by omega : m₃ ≤ m₂) A
      have hd1 := conj_pow_eq_conj_mul_pow (by omega : m₃ ≤ m₁) A
      have hd2 := conj_pow_eq_conj_mul_pow (by omega : m₃ ≤ m₂) A
      simp [Tinv, Sδ, Sγ, c, e, Fin.sum_univ_three]
      linear_combination (A₁ : ℝ) * h1 + (A₂ : ℝ) * h2 - (A₁ : ℝ) * hd1 - (A₂ : ℝ) * hd2
    have htail :
        |balancingRoot A ^ m₃ * Sγ - Tinv| ≤ (2 * (6 - (3 : ℕ))) * Y * balancingRoot A ^ m₄ := by
      rw [← hdecomp]
      have hneg :
          (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
            (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
            (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) =
          -((A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
            (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) +
            (A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆)) := by
        linear_combination hbinet
      rw [hneg, abs_neg]
      have ht4 := abs_mul_binet_diff_le hA (le_rfl : m₄ ≤ m₄) hY_pos hc₄
      have ht5 := abs_mul_binet_diff_le hA hm54 hY_pos hc₅
      have ht6 := abs_mul_binet_diff_le hA (hm65.trans hm54) hY_pos hc₆
      have htri1 := abs_add_le
        ((A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
          (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅))
        ((A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆))
      have htri2 := abs_add_le
        ((A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄))
        ((A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅))
      norm_num
      linarith
    rcases inv_step_trichotomy (by omega : 1 ≤ 3) hY_pos (pow_pos hγ_pos m₃)
        (pow_pos hγ_pos m₄) hS_lower hT_upper htail with hsq | hgap
    · left
      norm_num at hsq
      exact pow_sq_le_const_sq_imp_pow_le hγ_pos.le (by norm_num) hY_pos.le
        (by nlinarith [sq (balancingRoot A ^ m₃), sq Y])
    · right
      have hsplit : balancingRoot A ^ m₃ =
          balancingRoot A ^ (m₃ - m₄) * balancingRoot A ^ m₄ := by
        rw [← pow_add, Nat.sub_add_cancel hm43]
      rw [hsplit, mul_div_cancel_right₀ _ (pow_pos hγ_pos m₄).ne'] at hgap
      norm_num at hgap
      nlinarith [sq Y]

/-- **Step 4 (Equations `\label{ll}`–`\label{eqn18}`)**: Either
$A_1 \gamma^{m_1 - m_4} + A_2 \gamma^{m_2 - m_4} + A_3 \gamma^{m_3 - m_4} + A_4 = 0$, or
$\gamma(A)^{m_4} \le 6 Y$, or $\gamma(A)^{m_4 - m_5} \le 32 Y^2$. -/
theorem step_m4_m5 {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hc₁ : |(A₁ : ℝ)| ≤ Y) (hc₂ : |(A₂ : ℝ)| ≤ Y) (hc₃ : |(A₃ : ℝ)| ≤ Y)
    (hc₄ : |(A₄ : ℝ)| ≤ Y) (hc₅ : |(A₅ : ℝ)| ≤ Y) (hc₆ : |(A₆ : ℝ)| ≤ Y) :
    (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₄) + (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₄) +
        (A₃ : ℝ) * balancingRoot A ^ (m₃ - m₄) + (A₄ : ℝ) = 0 ∨
      balancingRoot A ^ m₄ ≤ 6 * Y ∨
      balancingRoot A ^ (m₄ - m₅) ≤ 32 * Y ^ 2 := by
  obtain ⟨hm65, hm54, hm43, hm32, hm21, hA₁, heq⟩ := hsol
  have hY_pos : 0 < Y := by linarith
  have hγ_pos : 0 < balancingRoot A := balancingRoot_pos hA
  let c : Fin 4 → ℤ := ![A₁, A₂, A₃, A₄]
  let e : Fin 4 → ℕ := ![m₁ - m₄, m₂ - m₄, m₃ - m₄, 0]
  let Sγ : ℝ := ∑ r : Fin 4, (c r : ℝ) * balancingRoot A ^ e r
  let Sδ : ℝ := ∑ r : Fin 4, (c r : ℝ) * balancingConj A ^ e r
  let Tinv : ℝ := balancingConj A ^ m₄ * Sδ
  have hSγ_eq :
      Sγ = (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₄) + (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₄) +
        (A₃ : ℝ) * balancingRoot A ^ (m₃ - m₄) + (A₄ : ℝ) := by
    simp [Sγ, c, e, Fin.sum_univ_four]
  by_cases hSγ0 : Sγ = 0
  · left; rwa [← hSγ_eq]
  · right
    have hc_bound : ∀ r : Fin 4, |(c r : ℝ)| ≤ Y := by
      intro r; fin_cases r <;> simp [c, hc₁, hc₂, hc₃, hc₄]
    have hS_lower : 1 / ((4 : ℕ) * Y) ≤ |Sγ| :=
      inv_mul_le_abs_sum_balancingRoot_pow hA (by omega : 1 ≤ 4) hY_pos hc_bound hSγ0
    have hT_upper : |Tinv| ≤ (4 : ℕ) * Y / balancingRoot A ^ m₄ := by
      dsimp only [Tinv]
      rw [abs_mul, abs_of_pos (pow_pos (balancingConj_pos hA) m₄),
        balancingConj_pow_eq_inv (by omega), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (abs_sum_balancingConj_pow_le hA hY_pos.le hc_bound e) (pow_nonneg hγ_pos.le m₄)
    have hbinet := six_term_binet_sum_zero hA heq
    have hdecomp :
        (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
          (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
          (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
          (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) =
        balancingRoot A ^ m₄ * Sγ - Tinv := by
      have h1 := shift_factor_identity (by omega : m₄ ≤ m₁) A
      have h2 := shift_factor_identity (by omega : m₄ ≤ m₂) A
      have h3 := shift_factor_identity (by omega : m₄ ≤ m₃) A
      have hd1 := conj_pow_eq_conj_mul_pow (by omega : m₄ ≤ m₁) A
      have hd2 := conj_pow_eq_conj_mul_pow (by omega : m₄ ≤ m₂) A
      have hd3 := conj_pow_eq_conj_mul_pow (by omega : m₄ ≤ m₃) A
      simp [Tinv, Sδ, Sγ, c, e, Fin.sum_univ_four]
      linear_combination (A₁ : ℝ) * h1 + (A₂ : ℝ) * h2 + (A₃ : ℝ) * h3 -
        (A₁ : ℝ) * hd1 - (A₂ : ℝ) * hd2 - (A₃ : ℝ) * hd3
    have htail :
        |balancingRoot A ^ m₄ * Sγ - Tinv| ≤ (2 * (6 - (4 : ℕ))) * Y * balancingRoot A ^ m₅ := by
      rw [← hdecomp]
      have hneg :
          (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
            (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
            (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
            (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) =
          -((A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) +
            (A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆)) := by
        linear_combination hbinet
      rw [hneg, abs_neg]
      have ht5 := abs_mul_binet_diff_le hA (le_rfl : m₅ ≤ m₅) hY_pos hc₅
      have ht6 := abs_mul_binet_diff_le hA hm65 hY_pos hc₆
      have htri := abs_add_le
        ((A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅))
        ((A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆))
      norm_num
      linarith
    rcases inv_step_trichotomy (by omega : 1 ≤ 4) hY_pos (pow_pos hγ_pos m₄)
        (pow_pos hγ_pos m₅) hS_lower hT_upper htail with hsq | hgap
    · left
      norm_num at hsq
      exact pow_sq_le_const_sq_imp_pow_le hγ_pos.le (by norm_num) hY_pos.le
        (by nlinarith [sq (balancingRoot A ^ m₄), sq Y])
    · right
      have hsplit : balancingRoot A ^ m₄ =
          balancingRoot A ^ (m₄ - m₅) * balancingRoot A ^ m₅ := by
        rw [← pow_add, Nat.sub_add_cancel hm54]
      rw [hsplit, mul_div_cancel_right₀ _ (pow_pos hγ_pos m₅).ne'] at hgap
      norm_num at hgap
      nlinarith [sq Y]

/-- **Step 5 (Equations `\label{eqn19}`–`\label{eqn21}`)**: Either
$A_1 \gamma^{m_1 - m_5} + A_2 \gamma^{m_2 - m_5} + A_3 \gamma^{m_3 - m_5} +
A_4 \gamma^{m_4 - m_5} + A_5 = 0$, or $\gamma(A)^{m_5} \le 8 Y$,
or $\gamma(A)^{m_5 - m_6} \le 20 Y^2$. -/
theorem step_m5_m6 {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hc₁ : |(A₁ : ℝ)| ≤ Y) (hc₂ : |(A₂ : ℝ)| ≤ Y) (hc₃ : |(A₃ : ℝ)| ≤ Y)
    (hc₄ : |(A₄ : ℝ)| ≤ Y) (hc₅ : |(A₅ : ℝ)| ≤ Y) (hc₆ : |(A₆ : ℝ)| ≤ Y) :
    (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₅) + (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₅) +
        (A₃ : ℝ) * balancingRoot A ^ (m₃ - m₅) + (A₄ : ℝ) * balancingRoot A ^ (m₄ - m₅) +
        (A₅ : ℝ) = 0 ∨
      balancingRoot A ^ m₅ ≤ 8 * Y ∨
      balancingRoot A ^ (m₅ - m₆) ≤ 20 * Y ^ 2 := by
  obtain ⟨hm65, hm54, hm43, hm32, hm21, hA₁, heq⟩ := hsol
  have hY_pos : 0 < Y := by linarith
  have hγ_pos : 0 < balancingRoot A := balancingRoot_pos hA
  let c : Fin 5 → ℤ := ![A₁, A₂, A₃, A₄, A₅]
  let e : Fin 5 → ℕ := ![m₁ - m₅, m₂ - m₅, m₃ - m₅, m₄ - m₅, 0]
  let Sγ : ℝ := ∑ r : Fin 5, (c r : ℝ) * balancingRoot A ^ e r
  let Sδ : ℝ := ∑ r : Fin 5, (c r : ℝ) * balancingConj A ^ e r
  let Tinv : ℝ := balancingConj A ^ m₅ * Sδ
  have hSγ_eq :
      Sγ = (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₅) + (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₅) +
        (A₃ : ℝ) * balancingRoot A ^ (m₃ - m₅) + (A₄ : ℝ) * balancingRoot A ^ (m₄ - m₅) +
        (A₅ : ℝ) := by
    simp [Sγ, c, e, Fin.sum_univ_five]
  by_cases hSγ0 : Sγ = 0
  · left; rwa [← hSγ_eq]
  · right
    have hc_bound : ∀ r : Fin 5, |(c r : ℝ)| ≤ Y := by
      intro r; fin_cases r <;> simp [c, hc₁, hc₂, hc₃, hc₄, hc₅]
    have hS_lower : 1 / ((5 : ℕ) * Y) ≤ |Sγ| :=
      inv_mul_le_abs_sum_balancingRoot_pow hA (by omega : 1 ≤ 5) hY_pos hc_bound hSγ0
    have hT_upper : |Tinv| ≤ (5 : ℕ) * Y / balancingRoot A ^ m₅ := by
      dsimp only [Tinv]
      rw [abs_mul, abs_of_pos (pow_pos (balancingConj_pos hA) m₅),
        balancingConj_pow_eq_inv (by omega), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (abs_sum_balancingConj_pow_le hA hY_pos.le hc_bound e) (pow_nonneg hγ_pos.le m₅)
    have hbinet := six_term_binet_sum_zero hA heq
    have hdecomp :
        (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
          (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
          (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
          (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
          (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) =
        balancingRoot A ^ m₅ * Sγ - Tinv := by
      have h1 := shift_factor_identity (by omega : m₅ ≤ m₁) A
      have h2 := shift_factor_identity (by omega : m₅ ≤ m₂) A
      have h3 := shift_factor_identity (by omega : m₅ ≤ m₃) A
      have h4 := shift_factor_identity (by omega : m₅ ≤ m₄) A
      have hd1 := conj_pow_eq_conj_mul_pow (by omega : m₅ ≤ m₁) A
      have hd2 := conj_pow_eq_conj_mul_pow (by omega : m₅ ≤ m₂) A
      have hd3 := conj_pow_eq_conj_mul_pow (by omega : m₅ ≤ m₃) A
      have hd4 := conj_pow_eq_conj_mul_pow (by omega : m₅ ≤ m₄) A
      simp [Tinv, Sδ, Sγ, c, e, Fin.sum_univ_five]
      linear_combination (A₁ : ℝ) * h1 + (A₂ : ℝ) * h2 + (A₃ : ℝ) * h3 + (A₄ : ℝ) * h4 -
        (A₁ : ℝ) * hd1 - (A₂ : ℝ) * hd2 - (A₃ : ℝ) * hd3 - (A₄ : ℝ) * hd4
    have htail :
        |balancingRoot A ^ m₅ * Sγ - Tinv| ≤ (2 * (6 - (5 : ℕ))) * Y * balancingRoot A ^ m₆ := by
      rw [← hdecomp]
      have hneg :
          (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
            (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
            (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
            (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
            (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) =
          -((A₆ : ℝ) * (balancingRoot A ^ m₆ - balancingConj A ^ m₆)) := by
        linear_combination hbinet
      rw [hneg, abs_neg]
      have ht6 := abs_mul_binet_diff_le hA (le_rfl : m₆ ≤ m₆) hY_pos hc₆
      norm_num
      rw [← abs_mul]
      exact ht6
    rcases inv_step_trichotomy (by omega : 1 ≤ 5) hY_pos (pow_pos hγ_pos m₅)
        (pow_pos hγ_pos m₆) hS_lower hT_upper htail with hsq | hgap
    · left
      norm_num at hsq
      exact pow_sq_le_const_sq_imp_pow_le hγ_pos.le (by norm_num) hY_pos.le
        (by nlinarith [sq (balancingRoot A ^ m₅), sq Y])
    · right
      have hsplit : balancingRoot A ^ m₅ =
          balancingRoot A ^ (m₅ - m₆) * balancingRoot A ^ m₆ := by
        rw [← pow_add, Nat.sub_add_cancel hm65]
      rw [hsplit, mul_div_cancel_right₀ _ (pow_pos hγ_pos m₆).ne'] at hgap
      norm_num at hgap
      nlinarith [sq Y]

/-- **Step 6 (Equations `\label{eqn22}`–`\label{eqn23}`)**: Either
$A_1 \gamma^{m_1 - m_6} + A_2 \gamma^{m_2 - m_6} + A_3 \gamma^{m_3 - m_6} +
A_4 \gamma^{m_4 - m_6} + A_5 \gamma^{m_5 - m_6} + A_6 = 0$ or $\gamma(A)^{m_6} \le 6 Y$. -/
theorem step_m6_final {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    {Y : ℝ} (hY : 1 ≤ Y)
    (hc₁ : |(A₁ : ℝ)| ≤ Y) (hc₂ : |(A₂ : ℝ)| ≤ Y) (hc₃ : |(A₃ : ℝ)| ≤ Y)
    (hc₄ : |(A₄ : ℝ)| ≤ Y) (hc₅ : |(A₅ : ℝ)| ≤ Y) (hc₆ : |(A₆ : ℝ)| ≤ Y) :
    (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₆) + (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₆) +
        (A₃ : ℝ) * balancingRoot A ^ (m₃ - m₆) + (A₄ : ℝ) * balancingRoot A ^ (m₄ - m₆) +
        (A₅ : ℝ) * balancingRoot A ^ (m₅ - m₆) + (A₆ : ℝ) = 0 ∨
      balancingRoot A ^ m₆ ≤ 6 * Y := by
  obtain ⟨hm65, hm54, hm43, hm32, hm21, hA₁, heq⟩ := hsol
  have hY_pos : 0 < Y := by linarith
  have hγ_pos : 0 < balancingRoot A := balancingRoot_pos hA
  let c : Fin 6 → ℤ := ![A₁, A₂, A₃, A₄, A₅, A₆]
  let e : Fin 6 → ℕ := ![m₁ - m₆, m₂ - m₆, m₃ - m₆, m₄ - m₆, m₅ - m₆, 0]
  let Sγ : ℝ := ∑ r : Fin 6, (c r : ℝ) * balancingRoot A ^ e r
  let Sδ : ℝ := ∑ r : Fin 6, (c r : ℝ) * balancingConj A ^ e r
  have hSγ_eq :
      Sγ = (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₆) + (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₆) +
        (A₃ : ℝ) * balancingRoot A ^ (m₃ - m₆) + (A₄ : ℝ) * balancingRoot A ^ (m₄ - m₆) +
        (A₅ : ℝ) * balancingRoot A ^ (m₅ - m₆) + (A₆ : ℝ) := by
    simp [Sγ, c, e, Fin.sum_univ_six]
  by_cases hSγ0 : Sγ = 0
  · left; rwa [← hSγ_eq]
  · right
    have hc_bound : ∀ r : Fin 6, |(c r : ℝ)| ≤ Y := by
      intro r; fin_cases r <;> simp [c, hc₁, hc₂, hc₃, hc₄, hc₅, hc₆]
    have hS_lower : 1 / ((6 : ℕ) * Y) ≤ |Sγ| :=
      inv_mul_le_abs_sum_balancingRoot_pow hA (by omega : 1 ≤ 6) hY_pos hc_bound hSγ0
    have hSδ_upper : |Sδ| ≤ (6 : ℕ) * Y :=
      abs_sum_balancingConj_pow_le hA hY_pos.le hc_bound e
    have hbinet := six_term_binet_sum_zero hA heq
    have hrel : balancingRoot A ^ m₆ * Sγ = balancingConj A ^ m₆ * Sδ := by
      have h1 := shift_factor_identity (by omega : m₆ ≤ m₁) A
      have h2 := shift_factor_identity (by omega : m₆ ≤ m₂) A
      have h3 := shift_factor_identity (by omega : m₆ ≤ m₃) A
      have h4 := shift_factor_identity (by omega : m₆ ≤ m₄) A
      have h5 := shift_factor_identity (by omega : m₆ ≤ m₅) A
      have hd1 := conj_pow_eq_conj_mul_pow (by omega : m₆ ≤ m₁) A
      have hd2 := conj_pow_eq_conj_mul_pow (by omega : m₆ ≤ m₂) A
      have hd3 := conj_pow_eq_conj_mul_pow (by omega : m₆ ≤ m₃) A
      have hd4 := conj_pow_eq_conj_mul_pow (by omega : m₆ ≤ m₄) A
      have hd5 := conj_pow_eq_conj_mul_pow (by omega : m₆ ≤ m₅) A
      simp [Sδ, Sγ, c, e, Fin.sum_univ_six]
      linear_combination hbinet - (A₁ : ℝ) * h1 - (A₂ : ℝ) * h2 - (A₃ : ℝ) * h3 -
        (A₄ : ℝ) * h4 - (A₅ : ℝ) * h5 +
        (A₁ : ℝ) * hd1 + (A₂ : ℝ) * hd2 + (A₃ : ℝ) * hd3 + (A₄ : ℝ) * hd4 + (A₅ : ℝ) * hd5
    have habs_rel : balancingRoot A ^ m₆ * |Sγ| = |Sδ| / balancingRoot A ^ m₆ := by
      have h := congrArg abs hrel
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hγ_pos m₆),
        abs_of_pos (pow_pos (balancingConj_pos hA) m₆),
        balancingConj_pow_eq_inv (by omega), inv_mul_eq_div] at h
      exact h
    have hlhs : balancingRoot A ^ m₆ / (6 * Y) ≤ balancingRoot A ^ m₆ * |Sγ| := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ_pos.le m₆)
      simpa only [Nat.cast_ofNat] using hS_lower
    have hrhs : |Sδ| / balancingRoot A ^ m₆ ≤ (6 * Y) / balancingRoot A ^ m₆ :=
      div_le_div_of_nonneg_right (by simpa only [Nat.cast_ofNat] using hSδ_upper)
        (pow_nonneg hγ_pos.le m₆)
    have hdiv : balancingRoot A ^ m₆ / (6 * Y) ≤ (6 * Y) / balancingRoot A ^ m₆ := by
      linarith
    have hsq : (balancingRoot A ^ m₆) ^ 2 ≤ (6 * Y) ^ 2 := by
      have hmul := (div_le_div_iff₀ (by positivity) (pow_pos hγ_pos m₆)).mp hdiv
      nlinarith [sq (balancingRoot A ^ m₆), sq (6 * Y)]
    exact pow_sq_le_const_sq_imp_pow_le hγ_pos.le (by norm_num) hY_pos.le hsq


end Papers.arxiv_2105_15127
