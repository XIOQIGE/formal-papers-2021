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

public import Papers.arxiv_2105_15127.Defs
import Mathlib.Data.Finset.Sort

/-!
# Parameter Bound and Normalization for `arXiv:2105.15127` (Section 2, Lemma 2.1)

This module proves, under standard Lean axioms, the upper bound on the recurrence parameter $A$
in terms of the coefficient height $X = \max(|C_1|, |C_2|, |C_3|, |C_4|, |C_5|, |C_6|)$ for
solutions of the six-term balancing-like Diophantine equation (Section 2, Lemma 2.1 of Patel and
Tiwari, `arXiv:2105.15127`), together with universal refutations of two false source claims and
the faithful reduction of a solution to the normalized sorted six-term homogeneous equation
`IsReducedSixTermEq`.

## Main declarations

* `Papers.arxiv_2105_15127.twoTerm_gcd_quotient_dvd`: strong-divisibility divisibility
  $(x_{n_1}(A) / x_{\gcd(n_1, n_2)}(A)) \mid c_2$ for two-term equations
  $c_1 x_{n_1}(A) = -c_2 x_{n_2}(A)$ with $n_1 > n_2 \ge 1$.
* `Papers.arxiv_2105_15127.twoTerm_param_le_and_index_le`: bounds $A \le |c_2|$ and
  $n_1 \le 2 + 2 \log |c_2| / \log \psi$ for two-term equations.
* `Papers.arxiv_2105_15127.strictAnti_sum_balancingRoot_gap_lt`: Binet dominance bound
  $\gamma(A)^{m_0 - m_1} < k M$ and $A - 1 < k M$ for strictly decreasing positive-index
  linear combinations $\sum_{i=0}^{k-1} c_i x_{m_i}(A) = 0$.
* `Papers.arxiv_2105_15127.eq1_upper_bound_counterexample` and
  `Papers.arxiv_2105_15127.not_forall_eq1_upper_bound`: counterexample at $A = 3, n = 2$ and
  universal refutation of $x_n(A) \le \gamma(A)^{n-1}$ in Eq. (1.1).
* `Papers.arxiv_2105_15127.lemma_2_1_counterexample` and
  `Papers.arxiv_2105_15127.lemma_2_1_not_forall`: explicit counterexample and universal
  refutation showing that $C_1 C_2 C_3 \ne 0$ and $C_1 x_{n_1}(A) \ne C_4 x_{n_4}(A)$ alone do
  not imply $A < 308 X$ when $C_4 = 0$ allows the remaining terms to cancel identically (e.g.,
  $C = (1, 1, 1, 0, 1, 1)$, $n = (2, 1, 0, 3, 2, 1)$, $A = 308$).
* `Papers.arxiv_2105_15127.coeff_bound_sharp`,
  `Papers.arxiv_2105_15127.coeff_bound_sharp_nonvacuous`, and
  `Papers.arxiv_2105_15127.coeff_bound_of_paperSolution`: repaired Lemma 2.1 proving
  $A \le 12 X$ (with non-vacuity witness) and hence $A < 308 X$ whenever
  $C_1 C_2 C_3 C_4 \ne 0$.
* `Papers.arxiv_2105_15127.exists_sortedSixTermEq_of_paperSolution`: faithfully normalizes any
  solution of Eq. (1.2) with $C_1 C_2 C_3 C_4 \ne 0$ to `IsReducedSixTermEq`,
  linking the sorted six-term homogeneous equation back to $(C_1, \dots, C_6; n_1, \dots, n_6)$
  via `netCoeff`, $m_1 = \max(n_1, n_4)$, $|A_r| \le 2 X$, zero-padding equivalences, and support
  inclusion.

## Source correspondence

* `main.tex` (`arXiv:2105.15127`):
  Section 1 Eq. (1.1) (lines 56–58; true two-sided bounds proved in
  `PaperLib.NumberTheory.BalancingSequence.Binet`) and Section 2 Lemma 2.1 (lines 117–209),
  Eq. (2.4) (`twoTerm_param_le_and_index_le`), and Eq. (2.9)
  (`exists_sortedSixTermEq_of_paperSolution`).

## Formalization notes

* Eq. (1.1) (`main.tex`, lines 56–58; invoked on
  line 133) asserts $\gamma^{n-2} \le x_n \le \gamma^{n-1}$ for all $n \ge 1$, whereas
  $x_n(A) \le \gamma(A)^{n-1}$ fails for every $A \ge 3$ and $n \ge 2$
  (`eq1_upper_bound_counterexample`, `not_forall_eq1_upper_bound`); the sharp upper bound is
  $x_n(A) < \gamma(A)^n$.
* In Lemma 2.1 (`main.tex`, lines 117–119), the hypothesis
  $C_1 C_2 C_3 \ne 0$ omits $C_4 \ne 0$. When $C_4 = 0$, $n_4 > n_5 = n_1$, $C_5 = C_1$,
  $n_6 = n_2$, $C_6 = C_2$, and $n_3 = 0$, we have $C_1 x_{n_1}(A) \ne C_4 x_{n_4}(A) = 0$ while
  the equation reduces to the identity $C_1 x_{n_1}(A) + C_2 x_{n_2}(A) = C_1 x_{n_1}(A) +
  C_2 x_{n_2}(A)$ for every integer $A \ge 3$, refuting $A < 308 X$ (`lemma_2_1_counterexample`,
  `lemma_2_1_not_forall`). Adding $C_4 \ne 0$ (i.e., $C_1 C_2 C_3 C_4 \ne 0$, which the proof
  tacitly assumes when swapping $(C_1, n_1)$ and $(C_4, n_4)$) restores $A \le 12 X < 308 X$.
-/

public section

namespace Papers.arxiv_2105_15127

open Int Real PaperLib.Int PaperLib.Real

/-! ### Two-term strong-divisibility bound (Case I, Subcase 1) -/

/-- In a two-term equation $c_1 x_{n_1}(A) = -c_2 x_{n_2}(A)$ with $A \ge 3$, $c_1, c_2 \ne 0$,
and $n_1 > n_2 \ge 1$, the integer quotient $x_{n_1}(A) / x_{\gcd(n_1, n_2)}(A)$ divides $c_2$. -/
theorem twoTerm_gcd_quotient_dvd {A : ℤ} (hA : 3 ≤ A) {c₁ c₂ : ℤ}
    {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn₁₂ : n₂ < n₁)
    (heq : c₁ * balancingLikeSeq A n₁ = -c₂ * balancingLikeSeq A n₂) :
    ∃ u : ℤ, 1 ≤ u ∧ balancingLikeSeq A n₁ = balancingLikeSeq A (Nat.gcd n₁ n₂) * u ∧
      u ∣ c₂ := by
  let d := Nat.gcd n₁ n₂
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right n₁ (by omega)
  have hd_dvd_n₁ : d ∣ n₁ := Nat.gcd_dvd_left n₁ n₂
  have hd_dvd_n₂ : d ∣ n₂ := Nat.gcd_dvd_right n₁ n₂
  obtain ⟨u, hu⟩ := balancingLikeSeq_dvd_of_dvd A hd_dvd_n₁
  obtain ⟨v, hv⟩ := balancingLikeSeq_dvd_of_dvd A hd_dvd_n₂
  have hxd_pos : 0 < balancingLikeSeq A d := balancingLikeSeq_pos (by omega) hd_pos
  have hx₁_pos : 0 < balancingLikeSeq A n₁ := balancingLikeSeq_pos (by omega) (by omega)
  have hu_pos : 1 ≤ u := by
    have : 0 < balancingLikeSeq A d * u := by linarith
    have : 0 < u := pos_of_mul_pos_right this hxd_pos.le
    omega
  have hgcd_eq :
      (Int.gcd (balancingLikeSeq A n₁) (balancingLikeSeq A n₂) : ℤ) = balancingLikeSeq A d :=
    natCast_gcd_balancingLikeSeq (by omega) n₁ n₂
  have hgcd_mul :
      Int.gcd (balancingLikeSeq A d * u) (balancingLikeSeq A d * v) =
        (balancingLikeSeq A d).natAbs * Int.gcd u v :=
    Int.gcd_mul_left (balancingLikeSeq A d) u v
  have hxd_natAbs : ((balancingLikeSeq A d).natAbs : ℤ) = balancingLikeSeq A d :=
    Int.natAbs_of_nonneg hxd_pos.le
  have hgcd_uv : Int.gcd u v = 1 := by
    have h1 :
        ((balancingLikeSeq A d).natAbs : ℤ) * (Int.gcd u v : ℤ) =
          ((balancingLikeSeq A d).natAbs : ℤ) * 1 := by
      calc ((balancingLikeSeq A d).natAbs : ℤ) * (Int.gcd u v : ℤ)
          = ((Int.gcd (balancingLikeSeq A d * u) (balancingLikeSeq A d * v) : ℕ) : ℤ) := by
              rw [hgcd_mul, Nat.cast_mul]
        _ = (Int.gcd (balancingLikeSeq A n₁) (balancingLikeSeq A n₂) : ℤ) := by rw [← hu, ← hv]
        _ = balancingLikeSeq A d := hgcd_eq
        _ = ((balancingLikeSeq A d).natAbs : ℤ) * 1 := by rw [hxd_natAbs, mul_one]
    have h2 : (Int.gcd u v : ℤ) = 1 := mul_left_cancel₀ (by omega) h1
    exact_mod_cast h2
  have hcop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr hgcd_uv
  have hcu_cv : balancingLikeSeq A d * (c₁ * u) = balancingLikeSeq A d * (-c₂ * v) := by
    calc balancingLikeSeq A d * (c₁ * u)
        = c₁ * (balancingLikeSeq A d * u) := by ring
      _ = c₁ * balancingLikeSeq A n₁ := by rw [← hu]
      _ = -c₂ * balancingLikeSeq A n₂ := heq
      _ = -c₂ * (balancingLikeSeq A d * v) := by rw [hv]
      _ = balancingLikeSeq A d * (-c₂ * v) := by ring
  have hcu_eq : c₁ * u = -c₂ * v := mul_left_cancel₀ hxd_pos.ne' hcu_cv
  have hu_dvd_mul : u ∣ c₂ * v := ⟨-c₁, by linear_combination hcu_eq⟩
  exact ⟨u, hu_pos, hu, hcop.dvd_of_dvd_mul_right hu_dvd_mul⟩

/-- For a two-term equation $c_1 x_{n_1}(A) = -c_2 x_{n_2}(A)$ with $A \ge 3$, $c_1, c_2 \ne 0$,
and $n_1 > n_2 \ge 1$, both $A \le |c₂|$ and
$n_1 \le 2 + 2 \log |c₂| / \log \psi$ (Eq. (2.4)). -/
theorem twoTerm_param_le_and_index_le {A : ℤ} (hA : 3 ≤ A) {c₁ c₂ : ℤ} (hc₂ : c₂ ≠ 0)
    {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn₁₂ : n₂ < n₁)
    (heq : c₁ * balancingLikeSeq A n₁ = -c₂ * balancingLikeSeq A n₂) :
    A ≤ |c₂| ∧
      (n₁ : ℝ) ≤ 2 + 2 * Real.log (|c₂| : ℝ) / Real.log minBalancingRoot := by
  obtain ⟨u, hu_pos, hu_eq, hu_dvd⟩ := twoTerm_gcd_quotient_dvd hA hn₂ hn₁₂ heq
  let d := Nat.gcd n₁ n₂
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right n₁ (by omega)
  have hd_le_n₂ : d ≤ n₂ := Nat.gcd_le_right n₁ (by omega)
  have hd_dvd_n₁ : d ∣ n₁ := Nat.gcd_dvd_left n₁ n₂
  let l := n₁ / d
  have hld : l * d = n₁ := Nat.div_mul_cancel hd_dvd_n₁
  have hl_ge : 2 ≤ l := by
    by_contra! hlt
    have : l ≤ 1 := by omega
    have : l * d ≤ 1 * d := Nat.mul_le_mul_right d this
    omega
  have hu_dvd_abs : u ∣ |c₂| := by
    rcases abs_cases c₂ with ⟨habs, _⟩ | ⟨habs, _⟩
    · rwa [habs]
    · rw [habs]; exact dvd_neg.mpr hu_dvd
  have hu_le_c₂ : u ≤ |c₂| := Int.le_of_dvd (abs_pos.mpr hc₂) hu_dvd_abs
  have hpow_le_u : balancingRoot A ^ ((l - 1) * d) ≤ (u : ℝ) := by
    rcases eq_or_lt_of_le hd_pos with hd1 | hd2
    · have hd1' : d = 1 := hd1.symm
      have hu_x : u = balancingLikeSeq A n₁ := by
        have h1 : balancingLikeSeq A 1 = 1 := balancingLikeSeq_one A
        have h2 : balancingLikeSeq A n₁ = 1 * u := by simpa only [d, hd1', h1] using hu_eq
        linarith
      have hsub_eq : (l - 1) * d = n₁ - 1 := by
        calc (l - 1) * d = l * d - 1 * d := Nat.sub_mul l 1 d
          _ = n₁ - 1 := by rw [hld, hd1', one_mul]
      rw [hsub_eq, hu_x]
      exact balancingRoot_pow_sub_one_le_balancingLikeSeq hA (by omega)
    · have hquot := balancingRoot_pow_lt_div_balancingLikeSeq hA hd_pos hl_ge
      have hxd_pos : (0 : ℝ) < (balancingLikeSeq A d : ℝ) := by
        exact_mod_cast balancingLikeSeq_pos (by omega) hd_pos
      have hx_cast :
          (balancingLikeSeq A (l * d) : ℝ) = (balancingLikeSeq A d : ℝ) * (u : ℝ) := by
        rw [hld]
        exact_mod_cast hu_eq
      rw [hx_cast, mul_div_cancel_left₀ _ hxd_pos.ne'] at hquot
      exact hquot.le
  have hA_le_u : A ≤ u := by
    have hk_pos : 1 ≤ (l - 1) * d := Nat.mul_pos (by omega) hd_pos
    have hγ_le_pow : balancingRoot A ≤ balancingRoot A ^ ((l - 1) * d) :=
      le_self_pow₀ (one_lt_balancingRoot hA).le (by omega)
    have hA_sub : (A : ℝ) - 1 < (u : ℝ) :=
      (sub_one_lt_balancingRoot hA).trans_le (hγ_le_pow.trans hpow_le_u)
    have hA_lt_u : (A : ℝ) < (u : ℝ) + 1 := by linarith
    have : A < u + 1 := by exact_mod_cast hA_lt_u
    omega
  refine ⟨hA_le_u.trans hu_le_c₂, ?_⟩
  have hu_le_c₂_real : (u : ℝ) ≤ ((|c₂| : ℤ) : ℝ) := by exact_mod_cast hu_le_c₂
  have hpow_le_c₂ : balancingRoot A ^ ((l - 1) * d) ≤ ((|c₂| : ℤ) : ℝ) :=
    hpow_le_u.trans hu_le_c₂_real
  have hlog_bound :=
    natCast_le_log_div_log_minBalancingRoot_of_pow_le hA ((l - 1) * d) hpow_le_c₂
  have hn₁_le : n₁ ≤ 2 * ((l - 1) * d) := by
    have hl2 : l ≤ 2 * (l - 1) := by omega
    calc n₁ = l * d := hld.symm
      _ ≤ (2 * (l - 1)) * d := Nat.mul_le_mul_right d hl2
      _ = 2 * ((l - 1) * d) := by ring
  have hn₁_real : (n₁ : ℝ) ≤ 2 * (((l - 1) * d : ℕ) : ℝ) := by exact_mod_cast hn₁_le
  rw [Int.cast_abs] at hlog_bound
  have h2 : (n₁ : ℝ) ≤ 2 * Real.log |(c₂ : ℝ)| / Real.log minBalancingRoot := by
    calc (n₁ : ℝ) ≤ 2 * (((l - 1) * d : ℕ) : ℝ) := hn₁_real
      _ ≤ 2 * (Real.log |(c₂ : ℝ)| / Real.log minBalancingRoot) := by linarith
      _ = 2 * Real.log |(c₂ : ℝ)| / Real.log minBalancingRoot := (mul_div_assoc _ _ _).symm
  linarith

/-! ### Binet dominance bound for strictly decreasing positive-index sums -/

/-- If $k \ge 2$, $m_0 > m_1 > \dots > m_{k-1} \ge 1$, $c_0 \ne 0$, $|c_i| \le M$ ($M > 0$), and
$\sum_{i=0}^{k-1} c_i x_{m_i}(A) = 0$ with $A \ge 3$, then
$\gamma(A)^{m_0 - m_1} < k M$ and $(A : \mathbb{R}) - 1 < k M$. -/
theorem strictAnti_sum_balancingRoot_gap_lt {A : ℤ} (hA : 3 ≤ A) {k : ℕ} (hk : 2 ≤ k)
    {m : Fin k → ℕ} (hm : StrictAnti m) (hm_pos : ∀ i, 1 ≤ m i)
    {c : Fin k → ℤ} (hc₀ : c ⟨0, by omega⟩ ≠ 0) {M : ℝ} (hM : 0 < M)
    (hc_bound : ∀ i, |(c i : ℝ)| ≤ M)
    (hsum : ∑ i : Fin k, c i * balancingLikeSeq A (m i) = 0) :
    balancingRoot A ^ (m ⟨0, by omega⟩ - m ⟨1, by omega⟩) < (k : ℝ) * M ∧
      (A : ℝ) - 1 < (k : ℝ) * M := by
  have : NeZero k := ⟨by omega⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hs_pos : 0 < Real.sqrt ((A : ℝ) ^ 2 - 4) := sqrt_sq_sub_four_pos hA
  have hreal_sum :
      ∑ i : Fin k, (c i : ℝ) * (balancingRoot A ^ m i - balancingConj A ^ m i) = 0 := by
    have h1 :
        Real.sqrt ((A : ℝ) ^ 2 - 4) *
          ((∑ i : Fin k, c i * balancingLikeSeq A (m i) : ℤ) : ℝ) = 0 := by
      rw [hsum, Int.cast_zero, mul_zero]
    push_cast at h1
    rw [Finset.mul_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_left_comm, sqrt_mul_cast_balancingLikeSeq (by omega) (m i)]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin k ↦ (c i : ℝ) * (balancingRoot A ^ m i - balancingConj A ^ m i))
    (Finset.mem_univ i₀)
  rw [hreal_sum] at hsplit
  have hlead_eq :
      (c i₀ : ℝ) * balancingRoot A ^ m i₀ =
        (c i₀ : ℝ) * balancingConj A ^ m i₀ -
          ∑ i ∈ Finset.univ.erase i₀,
            (c i : ℝ) * (balancingRoot A ^ m i - balancingConj A ^ m i) := by
    linear_combination hsplit
  have hγ_gt1 : 1 < balancingRoot A := one_lt_balancingRoot hA
  have hγ_pos : 0 < balancingRoot A := balancingRoot_pos hA
  have hδ_pos : 0 < balancingConj A := balancingConj_pos hA
  have hδ_lt1 : balancingConj A < 1 := balancingConj_lt_one hA
  have hterm₀_lt :
      |(c i₀ : ℝ) * balancingConj A ^ m i₀| < M * balancingRoot A ^ m i₁ := by
    rw [abs_mul, abs_of_pos (pow_pos hδ_pos (m i₀))]
    have hδ_pow_lt1 : balancingConj A ^ m i₀ < 1 :=
      pow_lt_one₀ hδ_pos.le hδ_lt1 (by have := hm_pos i₀; omega)
    have h1_le_γ : 1 ≤ balancingRoot A ^ m i₁ := one_le_pow₀ hγ_gt1.le
    have hδ_lt_γ : balancingConj A ^ m i₀ < balancingRoot A ^ m i₁ := hδ_pow_lt1.trans_le h1_le_γ
    calc |(c i₀ : ℝ)| * balancingConj A ^ m i₀
        ≤ M * balancingConj A ^ m i₀ :=
          mul_le_mul_of_nonneg_right (hc_bound i₀) (pow_nonneg hδ_pos.le _)
      _ < M * balancingRoot A ^ m i₁ := mul_lt_mul_of_pos_left hδ_lt_γ hM
  have herase_le :
      |∑ i ∈ Finset.univ.erase i₀,
          (c i : ℝ) * (balancingRoot A ^ m i - balancingConj A ^ m i)| ≤
        ((k - 1 : ℕ) : ℝ) * (M * balancingRoot A ^ m i₁) := by
    calc |∑ i ∈ Finset.univ.erase i₀,
            (c i : ℝ) * (balancingRoot A ^ m i - balancingConj A ^ m i)|
        ≤ ∑ i ∈ Finset.univ.erase i₀,
            |(c i : ℝ) * (balancingRoot A ^ m i - balancingConj A ^ m i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.univ.erase i₀).card • (M * balancingRoot A ^ m i₁) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ ?_
          have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hi_gt : i₁ ≤ i := by
            have hval : 0 < i.1 := Fin.pos_iff_ne_zero.mpr hi_ne
            exact Fin.le_iff_val_le_val.mpr (by simp [i₁]; omega)
          have hmi_le : m i ≤ m i₁ := hm.antitone hi_gt
          have hdiff_pos : 0 < balancingRoot A ^ m i - balancingConj A ^ m i := by
            have hγ_ge1 : 1 ≤ balancingRoot A ^ m i := one_le_pow₀ hγ_gt1.le
            have hδ_lt1' : balancingConj A ^ m i < 1 :=
              pow_lt_one₀ hδ_pos.le hδ_lt1 (by have := hm_pos i; omega)
            linarith
          have hdiff_le :
              balancingRoot A ^ m i - balancingConj A ^ m i ≤ balancingRoot A ^ m i₁ := by
            have hδp : 0 < balancingConj A ^ m i := pow_pos hδ_pos (m i)
            have hγp : balancingRoot A ^ m i ≤ balancingRoot A ^ m i₁ :=
              pow_le_pow_right₀ hγ_gt1.le hmi_le
            linarith
          rw [abs_mul, abs_of_pos hdiff_pos]
          exact mul_le_mul (hc_bound i) hdiff_le hdiff_pos.le hM.le
      _ = ((k - 1 : ℕ) : ℝ) * (M * balancingRoot A ^ m i₁) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  have hlead_abs :
      balancingRoot A ^ m i₀ ≤ |(c i₀ : ℝ) * balancingRoot A ^ m i₀| := by
    rw [abs_mul, abs_of_pos (pow_pos hγ_pos (m i₀))]
    have hc₀_ge1 : (1 : ℝ) ≤ |(c i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hc₀
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₀_ge1 (pow_nonneg hγ_pos.le _)
  have hk_cast : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
    have : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
    exact_mod_cast this
  have hpow_lt :
      balancingRoot A ^ m i₀ < ((k : ℝ) * M) * balancingRoot A ^ m i₁ := by
    have habs_tri :
        |(c i₀ : ℝ) * balancingRoot A ^ m i₀| ≤
          |(c i₀ : ℝ) * balancingConj A ^ m i₀| +
            |∑ i ∈ Finset.univ.erase i₀,
              (c i : ℝ) * (balancingRoot A ^ m i - balancingConj A ^ m i)| := by
      rw [hlead_eq]
      exact abs_sub _ _
    have hcomb :
        balancingRoot A ^ m i₀ <
          (((k - 1 : ℕ) : ℝ) + 1) * (M * balancingRoot A ^ m i₁) := by
      linarith
    rw [hk_cast] at hcomb
    linarith
  have hm_lt : m i₁ < m i₀ := hm (Fin.mk_lt_mk.mpr (by omega))
  have hsplit_pow :
      balancingRoot A ^ m i₀ =
        balancingRoot A ^ (m i₀ - m i₁) * balancingRoot A ^ m i₁ := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit_pow] at hpow_lt
  have hgap_lt : balancingRoot A ^ (m i₀ - m i₁) < (k : ℝ) * M :=
    lt_of_mul_lt_mul_right hpow_lt (pow_nonneg hγ_pos.le _)
  refine ⟨hgap_lt, ?_⟩
  have hγ_le_gap : balancingRoot A ≤ balancingRoot A ^ (m i₀ - m i₁) :=
    le_self_pow₀ hγ_gt1.le (by omega)
  exact (sub_one_lt_balancingRoot hA).trans_le (hγ_le_gap.trans hgap_lt.le)

/-! ### Net-coefficient support and Lemma 2.1 -/

private def activeSupport (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) (n₁ n₂ n₃ n₄ n₅ n₆ : ℕ) : Finset ℕ :=
  ({n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ).filter
    (fun n ↦ 0 < n ∧ netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n ≠ 0)

private lemma netCoeff_abs_le_two_mul {C₁ C₂ C₃ C₄ C₅ C₆ : ℤ} {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ}
    (h123 : n₃ < n₂ ∧ n₂ < n₁) (h456 : n₆ < n₅ ∧ n₅ < n₄) (n : ℕ) :
    |netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n| ≤
      2 * coeffBound C₁ C₂ C₃ C₄ C₅ C₆ := by
  have hb := abs_le_coeffBound C₁ C₂ C₃ C₄ C₅ C₆
  have hcb := coeffBound_nonneg C₁ C₂ C₃ C₄ C₅ C₆
  have hL :
      |(if n₁ = n then C₁ else 0) + (if n₂ = n then C₂ else 0) + (if n₃ = n then C₃ else 0)| ≤
        coeffBound C₁ C₂ C₃ C₄ C₅ C₆ := by
    split_ifs <;> (try simp only [add_zero, zero_add, abs_zero]) <;> omega
  have hR :
      |(if n₄ = n then C₄ else 0) + (if n₅ = n then C₅ else 0) + (if n₆ = n then C₆ else 0)| ≤
        coeffBound C₁ C₂ C₃ C₄ C₅ C₆ := by
    split_ifs <;> (try simp only [add_zero, zero_add, abs_zero]) <;> omega
  have heq :
      netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n =
        ((if n₁ = n then C₁ else 0) + (if n₂ = n then C₂ else 0) +
          (if n₃ = n then C₃ else 0)) -
        ((if n₄ = n then C₄ else 0) + (if n₅ = n then C₅ else 0) +
          (if n₆ = n then C₆ else 0)) := by
    rw [netCoeff_def]
    ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

private lemma sum_activeSupport_eq_zero {A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ} {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ}
    (hsol : IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆) :
    ∑ n ∈ activeSupport C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆,
      netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n * balancingLikeSeq A n = 0 := by
  let U : Finset ℕ := {n₁, n₂, n₃, n₄, n₅, n₆}
  have hfilter :
      ∑ n ∈ activeSupport C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆,
        netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n * balancingLikeSeq A n =
      ∑ n ∈ U,
        netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n * balancingLikeSeq A n := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn_not ↦ ?_
    simp only [activeSupport, Finset.mem_filter, not_and] at hn_not
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hnc0 : netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n = 0 := by
        by_contra hne
        exact hn_not ‹_› (by omega) hne
      simp [hnc0]
  rw [hfilter]
  have hsingle (k : ℕ) (hk : k ∈ U) (c : ℤ) :
      ∑ n ∈ U, (if k = n then c else 0) * balancingLikeSeq A n = c * balancingLikeSeq A k := by
    have : ∀ n ∈ U,
        (if k = n then c else 0) * balancingLikeSeq A n =
          if k = n then c * balancingLikeSeq A k else 0 := by
      intro n _
      split_ifs with h
      · subst h; rfl
      · simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq U k (fun _ ↦ c * balancingLikeSeq A k)]
    simp [hk]
  have hexpand :
      ∑ n ∈ U, netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n * balancingLikeSeq A n =
        C₁ * balancingLikeSeq A n₁ + C₂ * balancingLikeSeq A n₂ + C₃ * balancingLikeSeq A n₃ -
          C₄ * balancingLikeSeq A n₄ - C₅ * balancingLikeSeq A n₅ -
          C₆ * balancingLikeSeq A n₆ := by
    have hterm : ∀ n ∈ U,
        netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n * balancingLikeSeq A n =
          (if n₁ = n then C₁ else 0) * balancingLikeSeq A n +
            (if n₂ = n then C₂ else 0) * balancingLikeSeq A n +
            (if n₃ = n then C₃ else 0) * balancingLikeSeq A n -
            (if n₄ = n then C₄ else 0) * balancingLikeSeq A n -
            (if n₅ = n then C₅ else 0) * balancingLikeSeq A n -
            (if n₆ = n then C₆ else 0) * balancingLikeSeq A n := by
      intro n _
      rw [netCoeff_def]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsingle n₁ (by simp [U]) C₁, hsingle n₂ (by simp [U]) C₂, hsingle n₃ (by simp [U]) C₃,
      hsingle n₄ (by simp [U]) C₄, hsingle n₅ (by simp [U]) C₅, hsingle n₆ (by simp [U]) C₆]
  rw [hexpand]
  obtain ⟨_, _, _, _, _, heq⟩ := hsol
  linarith

private lemma max_mem_activeSupport {A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ}
    (hC₁ : C₁ ≠ 0) (hC₄ : C₄ ≠ 0) {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ}
    (hsol : IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆) :
    max n₁ n₄ ∈ activeSupport C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ := by
  obtain ⟨hn32, hn21, hn65, hn54, hneq, _⟩ := hsol
  rcases lt_trichotomy n₁ n₄ with hlt | heq | hgt
  · rw [max_eq_right hlt.le]
    refine Finset.mem_filter.mpr ⟨by simp, by omega, ?_⟩
    rw [netCoeff_def]
    simp only [show n₁ ≠ n₄ by omega, show n₂ ≠ n₄ by omega, show n₃ ≠ n₄ by omega,
      show n₅ ≠ n₄ by omega, show n₆ ≠ n₄ by omega, ↓reduceIte]
    omega
  · rw [max_eq_left heq.ge]
    refine Finset.mem_filter.mpr ⟨by simp, by omega, ?_⟩
    rw [netCoeff_def]
    simp only [heq, show n₂ ≠ n₄ by omega, show n₃ ≠ n₄ by omega,
      show n₅ ≠ n₄ by omega, show n₆ ≠ n₄ by omega, ↓reduceIte]
    intro hsub
    apply hneq
    rw [heq]
    have : C₁ = C₄ := by omega
    rw [this]
  · rw [max_eq_left hgt.le]
    refine Finset.mem_filter.mpr ⟨by simp, by omega, ?_⟩
    rw [netCoeff_def]
    simp only [show n₂ ≠ n₁ by omega, show n₃ ≠ n₁ by omega, show n₄ ≠ n₁ by omega,
      show n₅ ≠ n₁ by omega, show n₆ ≠ n₁ by omega, ↓reduceIte]
    omega

private lemma activeSupport_nonempty_and_card_le {A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ}
    (hC₁ : C₁ ≠ 0) (hC₄ : C₄ ≠ 0) {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ}
    (hsol : IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆) :
    (activeSupport C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆).Nonempty ∧
      (activeSupport C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆).card ≤ 6 := by
  refine ⟨⟨max n₁ n₄, max_mem_activeSupport hC₁ hC₄ hsol⟩, ?_⟩
  calc (activeSupport C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆).card
      ≤ ({n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ).card := Finset.card_filter_le _ _
    _ ≤ 6 := by
        refine (Finset.card_insert_le _ _).trans ?_
        have h2 : ({n₂, n₃, n₄, n₅, n₆} : Finset ℕ).card ≤ 5 := by
          refine (Finset.card_insert_le _ _).trans ?_
          have h3 : ({n₃, n₄, n₅, n₆} : Finset ℕ).card ≤ 4 := by
            refine (Finset.card_insert_le _ _).trans ?_
            have h4 : ({n₄, n₅, n₆} : Finset ℕ).card ≤ 3 := by
              refine (Finset.card_insert_le _ _).trans ?_
              have h5 : ({n₅, n₆} : Finset ℕ).card ≤ 2 :=
                (Finset.card_insert_le _ _).trans (by simp)
              omega
            omega
          omega
        omega

/-- **Counterexample to the upper bound in Eq. (1.1) (`arXiv:2105.15127`,
Section 1)**: At $A = 3$ and $n = 2$, $x_2(3) = 3 > (3 + \sqrt{5})/2 = \gamma(3)^{2-1}$,
refuting $x_n \le \gamma^{n-1}$ (the sharp upper bound is $x_n(A) < \gamma(A)^n$). -/
theorem eq1_upper_bound_counterexample :
    ¬ ((balancingLikeSeq 3 2 : ℝ) ≤ balancingRoot 3 ^ (2 - 1)) := by
  have hlt : balancingRoot 3 < (3 : ℤ) := balancingRoot_lt_cast (by omega)
  simp only [balancingLikeSeq_two]
  push_cast at hlt ⊢
  linarith

/-- **Universal refutation of the upper bound in Eq. (1.1)**: the inequality
$x_n(A) \le \gamma(A)^{n - 1}$ does not hold for all $A \ge 3$ and $n \ge 1$. -/
theorem not_forall_eq1_upper_bound :
    ¬ (∀ (A : ℤ), 3 ≤ A → ∀ (n : ℕ), 1 ≤ n →
      (balancingLikeSeq A n : ℝ) ≤ balancingRoot A ^ (n - 1)) := by
  intro h
  exact eq1_upper_bound_counterexample (h 3 (by omega) 2 (by omega))

/-- **Counterexample to the literal statement of Lemma 2.1 (`arXiv:2105.15127`, Section 2)**:
With $A = 308$, $(C_1, C_2, C_3, C_4, C_5, C_6) = (1, 1, 1, 0, 1, 1)$, and
$(n_1, n_2, n_3, n_4, n_5, n_6) = (2, 1, 0, 3, 2, 1)$, we have $A > 2$, $C_1 C_2 C_3 \ne 0$,
$n_1 > n_2 > n_3 \ge 0$, $n_4 > n_5 > n_6 \ge 0$, $C_1 x_{n_1}(A) \ne C_4 x_{n_4}(A)$, and
`IsPaperSolution`, yet $X = 1$ and $A = 308 \not< 308 X$. -/
theorem lemma_2_1_counterexample :
    let A : ℤ := 308
    let C₁ : ℤ := 1; let C₂ : ℤ := 1; let C₃ : ℤ := 1
    let C₄ : ℤ := 0; let C₅ : ℤ := 1; let C₆ : ℤ := 1
    let n₁ : ℕ := 2; let n₂ : ℕ := 1; let n₃ : ℕ := 0
    let n₄ : ℕ := 3; let n₅ : ℕ := 2; let n₆ : ℕ := 1
    3 ≤ A ∧ C₁ * C₂ * C₃ ≠ 0 ∧
      IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ ∧
      coeffBound C₁ C₂ C₃ C₄ C₅ C₆ = 1 ∧
      ¬ (A < 308 * coeffBound C₁ C₂ C₃ C₄ C₅ C₆) := by
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · simp [isPaperSolution_iff]
  · simp [coeffBound_def]
  · simp [coeffBound_def]

/-- **Universal refutation of the literal statement of Lemma 2.1**: without $C_4 \ne 0$,
the hypotheses $A \ge 3$, $C_1 C_2 C_3 \ne 0$, and `IsPaperSolution` do not imply
$A < 308 X$. -/
theorem lemma_2_1_not_forall :
    ¬ (∀ (A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) (n₁ n₂ n₃ n₄ n₅ n₆ : ℕ),
      3 ≤ A → C₁ * C₂ * C₃ ≠ 0 →
      IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ →
      A < 308 * coeffBound C₁ C₂ C₃ C₄ C₅ C₆) := by
  intro h
  obtain ⟨hA, hC, hsol, _, hnot⟩ := lemma_2_1_counterexample
  exact hnot (h 308 1 1 1 0 1 1 2 1 0 3 2 1 hA hC hsol)

/-- **Sharp parameter bound (repaired Lemma 2.1)**: For $A \ge 3$ and any solution of Eq. (1.2)
with $C_1 C_2 C_3 C_4 \ne 0$, one has $A \le 12 X$. -/
theorem coeff_bound_sharp {A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ} (hA : 3 ≤ A)
    (hC : C₁ * C₂ * C₃ * C₄ ≠ 0) {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ}
    (hsol : IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆) :
    A ≤ 12 * coeffBound C₁ C₂ C₃ C₄ C₅ C₆ := by
  have hC₁ : C₁ ≠ 0 := by intro h; simp [h] at hC
  have hC₄ : C₄ ≠ 0 := by intro h; simp [h] at hC
  let X := coeffBound C₁ C₂ C₃ C₄ C₅ C₆
  have hX_pos : 1 ≤ X := one_le_coeffBound_of_ne_zero hC₁ C₂ C₃ C₄ C₅ C₆
  let S := activeSupport C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆
  obtain ⟨hS_ne, hS_card⟩ := activeSupport_nonempty_and_card_le hC₁ hC₄ hsol
  let e : Fin S.card ≃ S := Fin.revPerm.trans (S.orderIsoOfFin rfl).toEquiv
  let m : Fin S.card → ℕ := fun i ↦ (e i).1
  let c : Fin S.card → ℤ := fun i ↦ netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ (m i)
  have hm_anti : StrictAnti m := fun i j hij ↦
    (S.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)
  have hm_pos : ∀ i, 1 ≤ m i := fun i ↦ by
    have hmem : m i ∈ S := (e i).2
    have h0 : 0 < m i := (Finset.mem_filter.mp hmem).2.1
    omega
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ (Finset.mem_filter.mp (e i).2).2.2
  have hsum_fin : ∑ i : Fin S.card, c i * balancingLikeSeq A (m i) = 0 := by
    have hcomp :
        ∑ i : Fin S.card, c i * balancingLikeSeq A (m i) =
          ∑ x : S, netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x.1 * balancingLikeSeq A x.1 :=
      Equiv.sum_comp e
        (fun x : S ↦ netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x.1 * balancingLikeSeq A x.1)
    rw [hcomp,
      Finset.sum_coe_sort S (fun n ↦ netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n *
        balancingLikeSeq A n)]
    exact sum_activeSupport_eq_zero hsol
  have hcard_ge1 : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hcard_ge2 : 2 ≤ S.card := by
    by_contra! hlt
    have hcard1 : S.card = 1 := by omega
    have hsum1 := hsum_fin
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at hsum1
    · have hne0 : c ⟨0, by omega⟩ ≠ 0 := hc_ne ⟨0, by omega⟩
      have hx0 : 0 < balancingLikeSeq A (m ⟨0, by omega⟩) :=
        balancingLikeSeq_pos (by omega) (hm_pos ⟨0, by omega⟩)
      exact mul_ne_zero hne0 hx0.ne' hsum1
    · intro j _ hj
      exfalso
      apply hj
      ext
      omega
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  obtain ⟨hn32, hn21, hn65, hn54, _, _⟩ := hsol
  have hM_pos : (0 : ℝ) < 2 * (X : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_pos
    linarith
  have hc_bound : ∀ i : Fin S.card, |(c i : ℝ)| ≤ 2 * (X : ℝ) := fun i ↦ by
    have h1 : |c i| ≤ 2 * X := netCoeff_abs_le_two_mul ⟨hn32, hn21⟩ ⟨hn65, hn54⟩ (m i)
    exact_mod_cast h1
  have hgap :=
    (strictAnti_sum_balancingRoot_gap_lt hA hcard_ge2 hm_anti hm_pos
      (hc_ne ⟨0, by omega⟩) hM_pos hc_bound hsum_fin).2
  have hcard_real : (S.card : ℝ) ≤ 6 := by exact_mod_cast hS_card
  have hA_sub : (A : ℝ) - 1 < 12 * (X : ℝ) := by nlinarith
  have hA_lt : ((A : ℤ) : ℝ) < ((12 * coeffBound C₁ C₂ C₃ C₄ C₅ C₆ + 1 : ℤ) : ℝ) := by
    push_cast; linarith
  have hA_lt_int : A < 12 * coeffBound C₁ C₂ C₃ C₄ C₅ C₆ + 1 := by exact_mod_cast hA_lt
  omega

/-- Non-vacuity witness for `coeff_bound_sharp` at $A = 3$,
$(C_1, C_2, C_3, C_4, C_5, C_6) = (2, -1, -1, 1, 1, 1)$, and
$(n_1, n_2, n_3, n_4, n_5, n_6) = (3, 2, 1, 3, 2, 1)$. -/
theorem coeff_bound_sharp_nonvacuous :
    3 ≤ (3 : ℤ) ∧ (2 : ℤ) * (-1) * (-1) * 1 ≠ 0 ∧
      IsPaperSolution 3 2 (-1) (-1) 1 1 1 3 2 1 3 2 1 ∧
      (3 : ℤ) ≤ 12 * coeffBound 2 (-1) (-1) 1 1 1 := by
  obtain ⟨hA, hC, hsol⟩ := isPaperSolution_nondegenerate_witness
  exact ⟨hA, hC, hsol, coeff_bound_sharp hA hC hsol⟩

/-- **Repaired Lemma 2.1 (`arXiv:2105.15127`, Section 2)**: For $A \ge 3$ and any solution of
Eq. (1.2) with $C_1 C_2 C_3 C_4 \ne 0$, one has $A < 308 X$. -/
theorem coeff_bound_of_paperSolution {A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ} (hA : 3 ≤ A)
    (hC : C₁ * C₂ * C₃ * C₄ ≠ 0) {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ}
    (hsol : IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆) :
    A < 308 * coeffBound C₁ C₂ C₃ C₄ C₅ C₆ := by
  have hC₁ : C₁ ≠ 0 := by intro h; simp [h] at hC
  have hX_pos : 1 ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ :=
    one_le_coeffBound_of_ne_zero hC₁ C₂ C₃ C₄ C₅ C₆
  have h12 := coeff_bound_sharp hA hC hsol
  omega

/-! ### Normalization to sorted six-term homogeneous form -/

/-- Every solution of Eq. (1.2) with $A \ge 3$ and $C_1 C_2 C_3 C_4 \ne 0$ faithfully
normalizes to a reduced sorted six-term homogeneous equation `IsReducedSixTermEq`. -/
theorem exists_sortedSixTermEq_of_paperSolution {A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ} (hA : 3 ≤ A)
    (hC : C₁ * C₂ * C₃ * C₄ ≠ 0) {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ}
    (hsol : IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆) :
    ∃ (A₁ A₂ A₃ A₄ A₅ A₆ : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ),
      IsReducedSixTermEq A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆
        A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ := by
  have hC₁ : C₁ ≠ 0 := by intro h; simp [h] at hC
  have hC₄ : C₄ ≠ 0 := by intro h; simp [h] at hC
  let X := coeffBound C₁ C₂ C₃ C₄ C₅ C₆
  let S := activeSupport C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆
  have hmax_mem : max n₁ n₄ ∈ S := max_mem_activeSupport hC₁ hC₄ hsol
  obtain ⟨hS_ne, hS_card⟩ := activeSupport_nonempty_and_card_le hC₁ hC₄ hsol
  let e : Fin S.card ≃ S := Fin.revPerm.trans (S.orderIsoOfFin rfl).toEquiv
  let m : Fin S.card → ℕ := fun i ↦ (e i).1
  let c : Fin S.card → ℤ := fun i ↦ netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ (m i)
  have hm_anti : StrictAnti m := fun i j hij ↦
    (S.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)
  have hm_pos : ∀ i, 1 ≤ m i := fun i ↦ by
    have h0 : 0 < m i := (Finset.mem_filter.mp (e i).2).2.1
    omega
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ (Finset.mem_filter.mp (e i).2).2.2
  have hsum_fin : ∑ i : Fin S.card, c i * balancingLikeSeq A (m i) = 0 := by
    have hcomp :
        ∑ i : Fin S.card, c i * balancingLikeSeq A (m i) =
          ∑ x : S, netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x.1 * balancingLikeSeq A x.1 :=
      Equiv.sum_comp e
        (fun x : S ↦ netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x.1 * balancingLikeSeq A x.1)
    rw [hcomp,
      Finset.sum_coe_sort S (fun n ↦ netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n *
        balancingLikeSeq A n)]
    exact sum_activeSupport_eq_zero hsol
  have hcard_ge1 : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
  have hcard_ge2 : 2 ≤ S.card := by
    by_contra! hlt
    have hcard1 : S.card = 1 := by omega
    have hsum1 := hsum_fin
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at hsum1
    · exact mul_ne_zero (hc_ne ⟨0, by omega⟩)
        (balancingLikeSeq_pos (by omega) (hm_pos ⟨0, by omega⟩)).ne' hsum1
    · intro j _ hj; exfalso; apply hj; ext; omega
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let idx : ℕ → ℕ := fun j ↦ if hj : j < S.card then m ⟨j, hj⟩ else 0
  let coeff : ℕ → ℤ := fun j ↦ if hj : j < S.card then c ⟨j, hj⟩ else 0
  have hidx_mono : ∀ j, idx (j + 1) ≤ idx j := fun j ↦ by
    dsimp only [idx]
    split_ifs with h1 h2 h2
    · exact (hm_anti (Fin.mk_lt_mk.mpr (by omega))).le
    · omega
    · omega
    · exact le_rfl
  have hidx_gt : idx 1 < idx 0 := by
    dsimp only [idx]
    simp only [show 1 < S.card by omega, show 0 < S.card by omega, ↓reduceDIte]
    exact hm_anti (Fin.mk_lt_mk.mpr (by omega))
  have hcoeff₀ : coeff 0 ≠ 0 := by
    dsimp only [coeff]
    simp only [show 0 < S.card by omega, ↓reduceDIte]
    exact hc_ne ⟨0, by omega⟩
  obtain ⟨hn32, hn21, hn65, hn54, _, _⟩ := hsol
  have hidx0_eq_max : idx 0 = max n₁ n₄ := by
    have h0lt : 0 < S.card := by omega
    have hidx0 : idx 0 = m ⟨0, h0lt⟩ := by simp [idx, h0lt]
    rw [hidx0]
    refine le_antisymm ?_ ?_
    · have hmem : m ⟨0, h0lt⟩ ∈ ({n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) :=
        (Finset.mem_filter.mp (e ⟨0, h0lt⟩).2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · let i : Fin S.card := e.symm ⟨max n₁ n₄, hmax_mem⟩
      have hmi : m i = max n₁ n₄ := by
        change (e (e.symm ⟨max n₁ n₄, hmax_mem⟩)).1 = max n₁ n₄
        simp
      rw [← hmi]
      exact hm_anti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have hcoeff_bound : ∀ j, |coeff j| ≤ 2 * X := fun j ↦ by
    dsimp only [coeff]
    split_ifs with hj
    · exact netCoeff_abs_le_two_mul ⟨hn32, hn21⟩ ⟨hn65, hn54⟩ (m ⟨j, hj⟩)
    · have := coeffBound_nonneg C₁ C₂ C₃ C₄ C₅ C₆
      simp; omega
  have hzero_iff : ∀ j, idx j = 0 ↔ coeff j = 0 := fun j ↦ by
    dsimp only [idx, coeff]
    split_ifs with hj
    · have h1 : 1 ≤ m ⟨j, hj⟩ := hm_pos ⟨j, hj⟩
      have h2 : c ⟨j, hj⟩ ≠ 0 := hc_ne ⟨j, hj⟩
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h h2⟩
    · simp
  have hmem_supp : ∀ j, idx j ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) := fun j ↦ by
    dsimp only [idx]
    split_ifs with hj
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp (e ⟨j, hj⟩).2).1
    · exact Finset.mem_insert_self 0 _
  have hnet_eq : ∀ n : ℕ, 1 ≤ n →
      (if idx 0 = n then coeff 0 else 0) + (if idx 1 = n then coeff 1 else 0) +
        (if idx 2 = n then coeff 2 else 0) + (if idx 3 = n then coeff 3 else 0) +
        (if idx 4 = n then coeff 4 else 0) + (if idx 5 = n then coeff 5 else 0) =
        netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n := fun n hn ↦ by
    have hsplit6 :
        (if idx 0 = n then coeff 0 else 0) + (if idx 1 = n then coeff 1 else 0) +
          (if idx 2 = n then coeff 2 else 0) + (if idx 3 = n then coeff 3 else 0) +
          (if idx 4 = n then coeff 4 else 0) + (if idx 5 = n then coeff 5 else 0) =
        ∑ j ∈ Finset.range 6, (if idx j = n then coeff j else 0) := by
      simp [Finset.sum_range_succ]
    have hrange_eq :
        ∑ j ∈ Finset.range S.card, (if idx j = n then coeff j else 0) =
          ∑ j ∈ Finset.range 6, (if idx j = n then coeff j else 0) := by
      refine Finset.sum_subset (Finset.range_mono hS_card) fun j _ hj_not ↦ ?_
      rw [Finset.mem_range] at hj_not
      simp [coeff, idx, hj_not]
    have hfin_range :
        ∑ i : Fin S.card, (if m i = n then c i else 0) =
          ∑ j ∈ Finset.range S.card, (if idx j = n then coeff j else 0) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [coeff, idx, hj]
    have hcomp :
        ∑ i : Fin S.card, (if m i = n then c i else 0) =
          ∑ x ∈ S, (if x = n then netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x else 0) := by
      calc ∑ i : Fin S.card, (if m i = n then c i else 0)
          = ∑ x : S,
              (if x.1 = n then netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x.1 else 0) :=
            Equiv.sum_comp e (fun x : S ↦
              if x.1 = n then netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x.1 else 0)
        _ = ∑ x ∈ S,
              (if x = n then netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x else 0) :=
            Finset.sum_coe_sort S (fun x ↦
              if x = n then netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ x else 0)
    rw [hsplit6, ← hrange_eq, ← hfin_range, hcomp, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · by_cases hU : n ∈ ({n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ)
      · symm
        by_contra hne
        exact hmem (Finset.mem_filter.mpr ⟨hU, by omega, hne⟩)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hU
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hU
        rw [netCoeff_def]
        simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]
  have hsum6 :
      coeff 0 * balancingLikeSeq A (idx 0) + coeff 1 * balancingLikeSeq A (idx 1) +
        coeff 2 * balancingLikeSeq A (idx 2) + coeff 3 * balancingLikeSeq A (idx 3) +
        coeff 4 * balancingLikeSeq A (idx 4) + coeff 5 * balancingLikeSeq A (idx 5) = 0 := by
    have hsplit6 :
        coeff 0 * balancingLikeSeq A (idx 0) + coeff 1 * balancingLikeSeq A (idx 1) +
          coeff 2 * balancingLikeSeq A (idx 2) + coeff 3 * balancingLikeSeq A (idx 3) +
          coeff 4 * balancingLikeSeq A (idx 4) + coeff 5 * balancingLikeSeq A (idx 5) =
        ∑ j ∈ Finset.range 6, coeff j * balancingLikeSeq A (idx j) := by
      simp [Finset.sum_range_succ]
    have hrange_eq :
        ∑ j ∈ Finset.range S.card, coeff j * balancingLikeSeq A (idx j) =
          ∑ j ∈ Finset.range 6, coeff j * balancingLikeSeq A (idx j) := by
      refine Finset.sum_subset (Finset.range_mono hS_card) fun j _ hj_not ↦ ?_
      rw [Finset.mem_range] at hj_not
      simp [coeff, idx, hj_not]
    have hfin_range :
        ∑ i : Fin S.card, c i * balancingLikeSeq A (m i) =
          ∑ j ∈ Finset.range S.card, coeff j * balancingLikeSeq A (idx j) := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [coeff, idx, hj]
    rw [hsplit6, ← hrange_eq, ← hfin_range, hsum_fin]
  exact ⟨coeff 0, coeff 1, coeff 2, coeff 3, coeff 4, coeff 5,
    idx 0, idx 1, idx 2, idx 3, idx 4, idx 5,
    ⟨⟨hidx_mono 4, hidx_mono 3, hidx_mono 2, hidx_mono 1, hidx_gt, hcoeff₀, hsum6⟩,
      hidx0_eq_max,
      hcoeff_bound 0, hcoeff_bound 1, hcoeff_bound 2, hcoeff_bound 3, hcoeff_bound 4,
      hcoeff_bound 5,
      hzero_iff 1, hzero_iff 2, hzero_iff 3, hzero_iff 4, hzero_iff 5,
      hmem_supp 1, hmem_supp 2, hmem_supp 3, hmem_supp 4, hmem_supp 5,
      hnet_eq⟩⟩

end Papers.arxiv_2105_15127
