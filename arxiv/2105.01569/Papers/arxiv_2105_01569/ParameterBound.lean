module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, Florian Luca, Robert
   Tichy, "On the Shorey-Tijdeman Diophantine equation involving terms of Lucas sequences",
   arXiv:2105.01569, https://arxiv.org/abs/2105.01569, DOI:
   https://doi.org/10.1016/j.indag.2021.08.001. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_01569.Basic

/-!
# Parameter Bound $r < 14 X$ for the Shorey–Tijdeman Lucas Equation

This module formalizes Section 1 of Ddamulira, Luca, and Tichy (`arXiv:2105.01569v2`):

1. The homogeneous two-term analysis ($C = D = 0$) establishing both $r \le \max\{|A|, |B|\}$ and
   the logarithmic index bound $0 < m < n \le 6 + 2 \frac{\log X}{\log \varphi}$
   (Eq. (8)).
2. The reduction of Eq. (7) ($A U_n + B U_m = C U_{n_1} + D U_{m_1}$) either to a
   two-term homogeneous equation or to the sorted four-term equation Eq. (9)
   $A_1 U_{n_1} + A_2 U_{n_2} + A_3 U_{n_3} + A_4 U_{n_4} = 0$ with $n_1 > n_2 \ge n_3 \ge n_4$,
   $A_1 A_2 A_3 \ne 0$, and coefficient height at most $2 X$.
3. The leading-gap estimate $\alpha_r^{n_1 - n_2} < 7 X_0$ (Eq. (10)) and the
   parameter bound $r < 14 X$ (Theorem 2, repaired both by $C = 0 \to D = 0$ and by the sharp
   non-degeneracy condition $C = 0 \to D = 0 \vee m \ne 0 \vee n \ne m_1$), together with
   explicit non-vacuity witnesses and an all-$r$ counterexample family demonstrating that $r$ is
   unbounded when $C = 0$, $D \ne 0$, and $m = 0$.

## Main declarations

* `Papers.arxiv_2105_01569.two_term_lucas_eq_bounds`: bounds $1 \le m$, $r \le \max\{|A|, |B|\}$,
  and $n \le 6 + 2 \log(\max\{|A|, |B|\}) / \log \varphi$ for $A U_n + B U_m = 0$.
* `Papers.arxiv_2105_01569.sortedFourTermLucasEq_rpow_gap_lt`: leading-gap bound
  $\alpha_r^{n_1 - n_2} < 7 X_0$ and $r < 7 X_0$ for sorted four-term equations.
* `Papers.arxiv_2105_01569.exists_twoTerm_or_sortedFourTerm_of_lucasPillaiEquation`: reduction
  from `LucasPillaiEquation` to the two-term or sorted four-term normal form with height $\le 2 X$
  and strict lower-index ordering $k_4 < k_3 < k_2$.
* `Papers.arxiv_2105_01569.parameter_bound_lt_fourteen_mul` and
  `Papers.arxiv_2105_01569.parameter_bound_lt_fourteen_mul_sharp`: Theorem 2 ($r < 14 X$).
* `Papers.arxiv_2105_01569.parameter_bound_nonvacuous`: unconditional non-degenerate witness
  for the joint hypotheses of `parameter_bound_lt_fourteen_mul` and `classification_of_solutions`.
* `Papers.arxiv_2105_01569.sortedFourTermLucasEq_nonvacuous`: unconditional non-degenerate
  witness for the joint hypotheses of `sortedFourTermLucasEq_rpow_gap_lt` and the step-down bounds.
* `Papers.arxiv_2105_01569.theorem2_unrepaired_counterexample_all_r` and
  `Papers.arxiv_2105_01569.theorem2_unrepaired_unbounded`: all-$r$ counterexample family and
  unboundedness theorem showing $r$ is unbounded without
  $C = 0 \to D = 0 \vee m \ne 0 \vee n \ne m_1$.
* `Papers.arxiv_2105_01569.theorem2_unrepaired_counterexample`: concrete $r = 14$ counterexample
  to the unrepaired statement when $C = 0$, $D \ne 0$, and $m = 0$.

## Source correspondence

* `main.tex` (`arXiv:2105.01569v2`):
  * Theorem 2 (lines 133–135) & proof (lines 136–185): `two_term_lucas_eq_bounds`,
    `sortedFourTermLucasEq_rpow_gap_lt`, `exists_twoTerm_or_sortedFourTerm_of_lucasPillaiEquation`,
    `parameter_bound_lt_fourteen_mul`.
  * Eq. (8) (line 158): `two_term_lucas_eq_bounds`.
  * Eq. (10) (line 181): `sortedFourTermLucasEq_rpow_gap_lt`.

## Formalization notes

* When $C = 0$, $D = A \ne 0$, $m = 0$, and $m_1 = n < n_1$, the equation
  $A U_n(r) + B U_0(r) = 0 \cdot U_{n_1}(r) + A U_n(r)$ holds for every $r \ge 1$ while
  satisfying $A B \ne 0$ and $A U_n(r) \ne C U_{n_1}(r)$, refuting $r < 14 X$ without
  $C = 0 \to D = 0$. Formalized in `theorem2_unrepaired_counterexample_all_r` and
  `theorem2_unrepaired_counterexample`; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2105_01569

open LehmerSequence

section TwoTermCase

/-- Homogeneous two-term Lucas equation analysis ($C = D = 0$, Eq. (8)):
if $r \ge 1$, $A \ne 0$, $B \ne 0$, $m < n$, and $A U_n(r) + B U_m(r) = 0$, then for
$M := \max\{|A|, |B|\}$ we have $1 \le m$, $r \le M$, and
$n \le 6 + 2 \frac{\log M}{\log \varphi}$. -/
theorem two_term_lucas_eq_bounds {r A B : ℤ} {n m : ℕ} (hr : 1 ≤ r) (hA : A ≠ 0) (hB : B ≠ 0)
    (hmn : m < n) (heq : A * lucasSeqInt r (-1) n + B * lucasSeqInt r (-1) m = 0) :
    1 ≤ m ∧ r ≤ max |A| |B| ∧
      (n : ℝ) ≤ 6 + 2 * (Real.log (max |A| |B| : ℝ) / Real.log Real.goldenRatio) := by
  have hm_pos : 1 ≤ m := by
    by_contra! hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    rw [lucasSeqInt_zero, mul_zero, add_zero, mul_eq_zero] at heq
    rcases heq with rfl | hUn0
    · exact hA rfl
    · exact (lucasSeqInt_neg_one_pos hr (by omega : 1 ≤ n)).ne' hUn0
  set M : ℤ := max |A| |B|
  have hM1 : 1 ≤ M := le_trans (Int.one_le_abs hB) (le_max_right _ _)
  have hBM : |B| ≤ M := le_max_right _ _
  set d : ℕ := Nat.gcd n m
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right n hm_pos
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n m
  have hd_dvd_m : d ∣ m := Nat.gcd_dvd_right n m
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm_pos hd_dvd_m
  have hd_lt_n : d < n := lt_of_le_of_lt hd_le_m hmn
  have h2d_le_n : 2 * d ≤ n := two_mul_le_of_dvd_of_lt hd_dvd_n hd_lt_n
  set Ud : ℤ := lucasSeqInt r (-1) d
  have hUd_pos : 0 < Ud := lucasSeqInt_neg_one_pos hr hd_pos
  obtain ⟨qn, hqn⟩ := lucasSeqInt_neg_one_dvd_of_dvd r hd_dvd_n
  obtain ⟨qm, hqm⟩ := lucasSeqInt_neg_one_dvd_of_dvd r hd_dvd_m
  have hqn_pos : 0 < qn := by
    have hUn_pos : 0 < lucasSeqInt r (-1) n := lucasSeqInt_neg_one_pos hr (by omega)
    rw [hqn] at hUn_pos
    exact pos_of_mul_pos_right hUn_pos hUd_pos.le
  have hgcd_one : Int.gcd qn qm = 1 := by
    have hg : Int.gcd (lucasSeqInt r (-1) n) (lucasSeqInt r (-1) m) = Ud.natAbs := by
      rw [gcd_lucasSeqInt_neg_one]
    rw [hqn, hqm, Int.gcd_mul_left] at hg
    change Ud.natAbs * Int.gcd qn qm = Ud.natAbs at hg
    have hUd_nat_pos : 0 < Ud.natAbs := Int.natAbs_pos.mpr hUd_pos.ne'
    exact Nat.eq_of_mul_eq_mul_left hUd_nat_pos (hg.trans (mul_one _).symm)
  have hqn_dvd_B : qn ∣ B := by
    have hmul : qn * A = (-B) * qm := by
      have h1 : Ud * (qn * A + qm * B) = 0 := by
        calc Ud * (qn * A + qm * B)
            = A * (Ud * qn) + B * (Ud * qm) := by ring
          _ = A * lucasSeqInt r (-1) n + B * lucasSeqInt r (-1) m := by rw [← hqn, ← hqm]
          _ = 0 := heq
      have h2 : qn * A + qm * B = 0 := (mul_eq_zero.mp h1).resolve_left hUd_pos.ne'
      linarith
    have hdvd_abs : qn.natAbs ∣ B.natAbs * qm.natAbs := by
      rw [← Int.natAbs_neg B, ← Int.natAbs_mul, ← hmul, Int.natAbs_mul]
      exact dvd_mul_right _ _
    have hcop : Nat.Coprime qn.natAbs qm.natAbs := hgcd_one
    exact Int.natAbs_dvd_natAbs.mp (hcop.dvd_of_dvd_mul_right hdvd_abs)
  have hqn_le_M : qn ≤ M := by
    have hnat : qn.natAbs ≤ B.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hB) (Int.natAbs_dvd_natAbs.mpr hqn_dvd_B)
    have h1 : (qn.natAbs : ℤ) ≤ (B.natAbs : ℤ) := Int.ofNat_le.mpr hnat
    rw [Int.natAbs_of_nonneg hqn_pos.le, Int.natCast_natAbs] at h1
    exact h1.trans hBM
  have hr_le_M : r ≤ M := by
    rcases eq_or_lt_of_le hd_pos with hd1 | hd2
    · obtain ⟨k, hk_eq⟩ := hd_dvd_n
      have hd_eq : d = 1 := hd1.symm
      rw [hd_eq, one_mul] at hk_eq
      have hk2 : 2 ≤ k := by omega
      have hq_eq : qn = lucasSeqInt r (-1) k := by
        have h1 : lucasSeqInt r (-1) n = lucasSeqInt r (-1) d * lucasSeqInt r (-1) k := by
          rw [hk_eq, hd_eq, lucasSeqInt_one, one_mul]
        rw [hqn, hd_eq, lucasSeqInt_one, one_mul] at h1
        simpa using h1
      have hr_le_Uk : r ≤ lucasSeqInt r (-1) k := by
        have hmono := lucasSeqInt_neg_one_mono hr hk2
        simpa [lucasSeqInt_two] using hmono
      linarith
    · obtain ⟨k, hk_eq⟩ := hd_dvd_n
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp [hk_eq] at hd_lt_n
        · simp [hk_eq] at hd_lt_n
        · omega
      have hq_real : (qn : ℝ) = (lucasSeqInt r (-1) (k * d) : ℝ) / (Ud : ℝ) := by
        have hUd_r : (Ud : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hUd_pos.ne'
        rw [eq_div_iff hUd_r, mul_comm, ← Int.cast_mul, ← hqn, hk_eq, mul_comm k d]
      have hr_lt_q : (r : ℝ) < (qn : ℝ) := by
        rw [hq_real]
        exact (lt_lucasCharRootPos r).trans (lucasCharRootPos_lt_div_lucasSeqInt hr hd2 hk2)
      have hr_lt_M : (r : ℝ) < (M : ℝ) := hr_lt_q.trans_le (by exact_mod_cast hqn_le_M)
      exact (Int.cast_lt.mp hr_lt_M).le
  have hn_log :
      (n : ℝ) ≤ 6 + 2 * (Real.log (M : ℝ) / Real.log Real.goldenRatio) := by
    set α := lucasCharRootPos r
    have hα_pos : 0 < α := lucasCharRootPos_pos r
    have hα1 : 1 < α := one_lt_lucasCharRootPos hr
    have hlow : α ^ ((n : ℤ) - 2) ≤ (lucasSeqInt r (-1) n : ℝ) :=
      lucasCharRootPos_zpow_sub_two_le hr (by omega)
    have hhigh : (Ud : ℝ) ≤ α ^ (d - 1) := le_lucasCharRootPos_pow_sub_one hr hd_pos
    have hqn_r : (qn : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqn_le_M
    have hUd_nn : (0 : ℝ) ≤ (Ud : ℝ) := by exact_mod_cast hUd_pos.le
    have hprod : α ^ ((n : ℤ) - 2) ≤ α ^ (d - 1) * (M : ℝ) := by
      calc α ^ ((n : ℤ) - 2) ≤ (lucasSeqInt r (-1) n : ℝ) := hlow
        _ = (Ud : ℝ) * (qn : ℝ) := by rw [hqn, Int.cast_mul]
        _ ≤ α ^ (d - 1) * (M : ℝ) := mul_le_mul hhigh hqn_r (by positivity) (by positivity)
    have hdm1 : (α ^ (d - 1) : ℝ) = α ^ ((d : ℤ) - 1) := by
      have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
      rw [← zpow_natCast, hd1]
    have hzpow_le : α ^ ((n : ℤ) - (d : ℤ) - 3) ≤ (M : ℝ) := by
      have h1 : α ^ ((n : ℤ) - (d : ℤ) - 3) ≤ α ^ ((n : ℤ) - (d : ℤ) - 1) :=
        zpow_le_zpow_right₀ hα1.le (by omega)
      have h2 : α ^ ((n : ℤ) - (d : ℤ) - 1) ≤ (M : ℝ) := by
        have hmul_pos : 0 < α ^ (-((d : ℤ) - 1)) := zpow_pos hα_pos _
        have hstep := mul_le_mul_of_nonneg_left hprod hmul_pos.le
        rw [← zpow_add₀ hα_pos.ne', hdm1, ← mul_assoc, ← zpow_add₀ hα_pos.ne'] at hstep
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hstep
      exact h1.trans h2
    have hM_real1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hlog := le_log_div_log_goldenRatio_of_zpow_le hr hM_real1 hzpow_le
    push_cast at hlog
    have h2d_r : 2 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2d_le_n
    linarith
  exact ⟨hm_pos, hr_le_M, by simpa [M] using hn_log⟩

end TwoTermCase

section FourTermGap

/-- Leading exponential gap bound (Eq. (10)): for a sorted four-term equation
$A_1 U_{n_1} + A_2 U_{n_2} + A_3 U_{n_3} + A_4 U_{n_4} = 0$ with $r \ge 1$ and height
$X_0 := \mathrm{coeffMax}(A_1, A_2, A_3, A_4)$, we have $\alpha_r^{n_1 - n_2} < 7 X_0$,
$r < 7 X_0$, and $n_1 - n_2 < \log(7 X_0) / \log \varphi$. -/
theorem sortedFourTermLucasEq_rpow_gap_lt {r A₁ A₂ A₃ A₄ : ℤ} {n₁ n₂ n₃ n₄ : ℕ} (hr : 1 ≤ r)
    (h : SortedFourTermLucasEq r A₁ A₂ A₃ A₄ n₁ n₂ n₃ n₄) :
    lucasCharRootPos r ^ (n₁ - n₂) < 7 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ∧
      r < 7 * coeffMax A₁ A₂ A₃ A₄ ∧
      ((n₁ - n₂ : ℕ) : ℝ) <
        Real.log (7 * (coeffMax A₁ A₂ A₃ A₄ : ℝ)) / Real.log Real.goldenRatio := by
  rcases h with ⟨hn43, hn32, hn21, hA1, _, _, heq⟩
  set X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
  have hX1 : 1 ≤ X₀ := one_le_coeffMax_of_first_ne_zero A₂ A₃ A₄ hA1
  have hX_pos : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast (by omega : 0 < X₀)
  set α := lucasCharRootPos r
  set β := lucasCharRootNeg r
  have hα0 : 0 < α := lucasCharRootPos_pos r
  have hα1 : 1 < α := one_lt_lucasCharRootPos hr
  have hβ_lt1 : |β| < 1 := abs_lucasCharRootNeg_lt_one hr
  have hlin : (A₁ : ℝ) * α ^ n₁ =
      (-(A₂ : ℝ) * (α ^ n₂ - β ^ n₂)) +
        ((-(A₃ : ℝ) * (α ^ n₃ - β ^ n₃)) +
          ((-(A₄ : ℝ) * (α ^ n₄ - β ^ n₄)) + (A₁ : ℝ) * β ^ n₁)) := by
    have h0 : (α - β) * ((A₁ : ℝ) * lucasSeqInt r (-1) n₁ + (A₂ : ℝ) * lucasSeqInt r (-1) n₂ +
        (A₃ : ℝ) * lucasSeqInt r (-1) n₃ + (A₄ : ℝ) * lucasSeqInt r (-1) n₄) = 0 := by
      have heq_r : (A₁ : ℝ) * lucasSeqInt r (-1) n₁ + (A₂ : ℝ) * lucasSeqInt r (-1) n₂ +
          (A₃ : ℝ) * lucasSeqInt r (-1) n₃ + (A₄ : ℝ) * lucasSeqInt r (-1) n₄ = 0 := by
        exact_mod_cast heq
      rw [heq_r, mul_zero]
    have hb1 := sub_mul_cast_lucasSeqInt_neg_one_real r n₁
    have hb2 := sub_mul_cast_lucasSeqInt_neg_one_real r n₂
    have hb3 := sub_mul_cast_lucasSeqInt_neg_one_real r n₃
    have hb4 := sub_mul_cast_lucasSeqInt_neg_one_real r n₄
    linear_combination h0 - (A₁ : ℝ) * hb1 - (A₂ : ℝ) * hb2 - (A₃ : ℝ) * hb3 - (A₄ : ℝ) * hb4
  have hA1_r : (1 : ℝ) ≤ |(A₁ : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA1
  have hA2_r : |(A₂ : ℝ)| ≤ (X₀ : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast abs_second_le_coeffMax A₁ A₂ A₃ A₄
  have hA3_r : |(A₃ : ℝ)| ≤ (X₀ : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast abs_third_le_coeffMax A₁ A₂ A₃ A₄
  have hA4_r : |(A₄ : ℝ)| ≤ (X₀ : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast abs_fourth_le_coeffMax A₁ A₂ A₃ A₄
  have hA1X_r : |(A₁ : ℝ)| ≤ (X₀ : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast abs_first_le_coeffMax A₁ A₂ A₃ A₄
  have hβn1 : |β ^ n₁| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hβ_lt1.le
  have hαn2_ge1 : 1 ≤ α ^ n₂ := one_le_pow₀ hα1.le
  have hrhs_lt : |(A₁ : ℝ) * α ^ n₁| < 7 * (X₀ : ℝ) * α ^ n₂ := by
    have htri : |(A₁ : ℝ) * α ^ n₁| ≤
        |(A₂ : ℝ)| * |α ^ n₂ - β ^ n₂| + |(A₃ : ℝ)| * |α ^ n₃ - β ^ n₃| +
          |(A₄ : ℝ)| * |α ^ n₄ - β ^ n₄| + |(A₁ : ℝ)| * |β ^ n₁| := by
      rw [hlin]
      have t1 := abs_add_le (-(A₂ : ℝ) * (α ^ n₂ - β ^ n₂))
        ((-(A₃ : ℝ) * (α ^ n₃ - β ^ n₃)) +
          ((-(A₄ : ℝ) * (α ^ n₄ - β ^ n₄)) + (A₁ : ℝ) * β ^ n₁))
      have t2 := abs_add_le (-(A₃ : ℝ) * (α ^ n₃ - β ^ n₃))
        ((-(A₄ : ℝ) * (α ^ n₄ - β ^ n₄)) + (A₁ : ℝ) * β ^ n₁)
      have t3 := abs_add_le (-(A₄ : ℝ) * (α ^ n₄ - β ^ n₄)) ((A₁ : ℝ) * β ^ n₁)
      simp only [abs_neg, abs_mul] at t1 t2 t3
      linarith
    have h4 : |(A₁ : ℝ)| * |β ^ n₁| ≤ (X₀ : ℝ) * α ^ n₂ := by
      calc |(A₁ : ℝ)| * |β ^ n₁| ≤ (X₀ : ℝ) * 1 := mul_le_mul hA1X_r hβn1 (abs_nonneg _) hX_pos.le
        _ ≤ (X₀ : ℝ) * α ^ n₂ := mul_le_mul_of_nonneg_left hαn2_ge1 hX_pos.le
    rcases Nat.eq_zero_or_pos n₂ with hn2_0 | hn2_pos
    · have hn3_0 : n₃ = 0 := by omega
      have hn4_0 : n₄ = 0 := by omega
      rw [hn2_0, pow_zero] at h4
      simp only [hn2_0, hn3_0, hn4_0, pow_zero, sub_self, abs_zero, mul_zero, add_zero, zero_add]
        at htri ⊢
      linarith
    · have hd2 := abs_pow_sub_pow_lucasCharRoot_lt_two_mul hr hn2_pos le_rfl
      have hd3 := abs_pow_sub_pow_lucasCharRoot_lt_two_mul hr hn2_pos hn32
      have hd4 := abs_pow_sub_pow_lucasCharRoot_lt_two_mul hr hn2_pos (hn43.trans hn32)
      change |α ^ n₂ - β ^ n₂| < 2 * α ^ n₂ at hd2
      change |α ^ n₃ - β ^ n₃| < 2 * α ^ n₂ at hd3
      change |α ^ n₄ - β ^ n₄| < 2 * α ^ n₂ at hd4
      have h1 : |(A₂ : ℝ)| * |α ^ n₂ - β ^ n₂| ≤ (X₀ : ℝ) * (2 * α ^ n₂) :=
        mul_le_mul hA2_r hd2.le (abs_nonneg _) hX_pos.le
      have h2 : |(A₃ : ℝ)| * |α ^ n₃ - β ^ n₃| ≤ (X₀ : ℝ) * (2 * α ^ n₂) :=
        mul_le_mul hA3_r hd3.le (abs_nonneg _) hX_pos.le
      have h3 : |(A₄ : ℝ)| * |α ^ n₄ - β ^ n₄| ≤ (X₀ : ℝ) * (2 * α ^ n₂) :=
        mul_le_mul hA4_r hd4.le (abs_nonneg _) hX_pos.le
      have h4_lt : |(A₁ : ℝ)| * |β ^ n₁| < (X₀ : ℝ) * α ^ n₂ := by
        have h1_lt : (1 : ℝ) < α ^ n₂ := one_lt_pow₀ hα1 hn2_pos.ne'
        calc |(A₁ : ℝ)| * |β ^ n₁| ≤ (X₀ : ℝ) * 1 :=
              mul_le_mul hA1X_r hβn1 (abs_nonneg _) hX_pos.le
          _ < (X₀ : ℝ) * α ^ n₂ := mul_lt_mul_of_pos_left h1_lt hX_pos
      linarith
  have hgap : α ^ (n₁ - n₂) < 7 * (X₀ : ℝ) := by
    have hmul_lt : α ^ n₁ < 7 * (X₀ : ℝ) * α ^ n₂ := by
      have hle : α ^ n₁ ≤ |(A₁ : ℝ) * α ^ n₁| := by
        rw [abs_mul, abs_of_pos (pow_pos hα0 n₁)]
        nlinarith [pow_pos hα0 n₁]
      exact hle.trans_lt hrhs_lt
    have hsplit : α ^ n₁ = α ^ (n₁ - n₂) * α ^ n₂ := by
      rw [← pow_add, Nat.sub_add_cancel hn21.le]
    rw [hsplit] at hmul_lt
    exact lt_of_mul_lt_mul_right hmul_lt (pow_nonneg hα0.le n₂)
  have hr_lt : r < 7 * X₀ := by
    have hr_α : (r : ℝ) < α ^ (n₁ - n₂) :=
      (lt_lucasCharRootPos r).trans_le
        (le_self_pow₀ hα1.le (by omega : n₁ - n₂ ≠ 0))
    have hcast : (r : ℝ) < ((7 * X₀ : ℤ) : ℝ) := by
      push_cast; exact hr_α.trans hgap
    exact Int.cast_lt.mp hcast
  exact ⟨hgap, hr_lt, lt_log_div_log_goldenRatio_of_pow_lt hr hgap⟩

end FourTermGap

section ReductionAndTheorem2

private lemma sort_three_distinct_lucas {a b c : ℕ} {x y z : ℤ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ (A₂ A₃ A₄ : ℤ) (k₂ k₃ k₄ : ℕ),
      min a (min b c) ≤ k₄ ∧ k₄ < k₃ ∧ k₃ < k₂ ∧ k₂ ≤ max a (max b c) ∧
      k₂ = max a (max b c) ∧
      (a = k₂ ∨ a = k₃ ∨ a = k₄) ∧
      (b = k₂ ∨ b = k₃ ∨ b = k₄) ∧
      (c = k₂ ∨ c = k₃ ∨ c = k₄) ∧
      A₂ ≠ 0 ∧ A₃ ≠ 0 ∧ A₄ ≠ 0 ∧
      max |A₂| (max |A₃| |A₄|) ≤ max |x| (max |y| |z|) ∧
      ∀ s : ℕ → ℤ,
        x * s a + y * s b + z * s c = A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄ := by
  have hax := abs_nonneg x
  have hay := abs_nonneg y
  have haz := abs_nonneg z
  rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
  · rcases lt_trichotomy c a with hca | rfl | hac_lt
    · exact ⟨y, x, z, b, a, c, by omega, hca, hab_lt, by omega, by omega,
        Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), hy, hx, hz, by omega,
        fun _ ↦ by ring⟩
    · exact absurd rfl hac
    · rcases lt_trichotomy c b with hcb | rfl | hbc_lt
      · exact ⟨y, z, x, b, c, a, by omega, hac_lt, hcb, by omega, by omega,
          Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), hy, hz, hx, by omega,
          fun _ ↦ by ring⟩
      · exact absurd rfl hbc
      · exact ⟨z, y, x, c, b, a, by omega, hab_lt, hbc_lt, by omega, by omega,
          Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, hz, hy, hx, by omega,
          fun _ ↦ by ring⟩
  · exact absurd rfl hab
  · rcases lt_trichotomy c b with hcb | rfl | hbc_lt
    · exact ⟨x, y, z, a, b, c, by omega, hcb, hba_lt, by omega, by omega,
        Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hx, hy, hz, by omega,
        fun _ ↦ by ring⟩
    · exact absurd rfl hbc
    · rcases lt_trichotomy c a with hca | rfl | hac_lt
      · exact ⟨x, z, y, a, c, b, by omega, hbc_lt, hca, by omega, by omega,
          Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hx, hz, hy, by omega,
          fun _ ↦ by ring⟩
      · exact absurd rfl hac
      · exact ⟨z, x, y, c, a, b, by omega, hba_lt, hac_lt, by omega, by omega,
          Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, hz, hx, hy, by omega,
          fun _ ↦ by ring⟩

private lemma mem_three_to_four {x k₁ k₂ k₃ k₄ : ℕ} (h : x = k₁ ∨ x = k₂ ∨ x = k₃) :
    x = k₁ ∨ x = k₂ ∨ x = k₃ ∨ x = k₄ := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private lemma coeffMax_three_zero_le_two_mul {B₁ B₂ B₃ X : ℤ} (hX0 : 0 ≤ X)
    (hmax : max |B₁| (max |B₂| |B₃|) ≤ 2 * X) :
    coeffMax B₁ B₂ B₃ 0 ≤ 2 * X := by
  rw [coeffMax_def, abs_zero]
  have h1 : |B₁| ≤ 2 * X := (le_max_left _ _).trans hmax
  have h2 : |B₂| ≤ 2 * X := (le_max_left _ _).trans ((le_max_right _ _).trans hmax)
  have h3 : |B₃| ≤ 2 * X := (le_max_right _ _).trans ((le_max_right _ _).trans hmax)
  exact max_le (max_le h1 h2) (max_le h3 (by linarith))

private lemma reduce_three_term_form {r A B C : ℤ} {n m n₁ : ℕ} (hr : 1 ≤ r) (hA : A ≠ 0)
    (hB : B ≠ 0) (hC : C ≠ 0) (hmn : m < n) (hn₁_pos : 1 ≤ n₁)
    (hne : A * lucasSeqInt r (-1) n ≠ C * lucasSeqInt r (-1) n₁)
    (heq : A * lucasSeqInt r (-1) n + B * lucasSeqInt r (-1) m = C * lucasSeqInt r (-1) n₁)
    {X : ℤ} (hAX : |A| ≤ 2 * X) (hACX : |A - C| ≤ 2 * X) (hBX : |B| ≤ X) (hCX : |C| ≤ X) :
    (∃ A' B' : ℤ, ∃ n' m' : ℕ,
      A' ≠ 0 ∧ B' ≠ 0 ∧ m' < n' ∧ max |A'| |B'| ≤ 2 * X ∧
      n' = max n n₁ ∧ n ≤ n' ∧ m ≤ n' ∧ n₁ ≤ n' ∧
      A' * lucasSeqInt r (-1) n' + B' * lucasSeqInt r (-1) m' = 0 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ s : ℕ → ℤ, s 0 = 0 → ε * (A * s n + B * s m - C * s n₁) = A' * s n' + B' * s m') ∨
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ k₁ k₂ k₃ k₄ : ℕ,
      SortedFourTermLucasEq r A₁ A₂ A₃ A₄ k₁ k₂ k₃ k₄ ∧
      k₁ = max n n₁ ∧
      (n = k₁ ∨ n = k₂ ∨ n = k₃ ∨ n = k₄) ∧
      (m = k₁ ∨ m = k₂ ∨ m = k₃ ∨ m = k₄) ∧
      (n₁ = k₁ ∨ n₁ = k₂ ∨ n₁ = k₃ ∨ n₁ = k₄) ∧
      (0 = k₁ ∨ 0 = k₂ ∨ 0 = k₃ ∨ 0 = k₄) ∧
      coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧ (A₄ = 0 → k₄ = 0) ∧
      k₄ < k₃ ∧ k₃ < k₂ ∧
      ∀ s : ℕ → ℤ, s 0 = 0 →
        A * s n + B * s m - C * s n₁ = A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄) := by
  have hX0 : 0 ≤ X := (abs_nonneg B).trans hBX
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · subst hm0
    rw [lucasSeqInt_zero, mul_zero, add_zero] at heq
    have hnn₁ : n ≠ n₁ := fun h ↦ hne (by rw [h] at heq ⊢; exact heq)
    rcases lt_trichotomy n n₁ with hlt | rfl | hgt
    · refine Or.inl ⟨-C, A, n₁, n, neg_ne_zero.mpr hC, hA, hlt, ?_, by omega, by omega, by omega,
        by omega, ?_, ?_⟩
      · rw [abs_neg]; exact max_le (by linarith) hAX
      · linarith
      · exact ⟨1, Or.inl rfl, fun s hs ↦ by rw [hs]; ring⟩
    · exact absurd rfl hnn₁
    · refine Or.inl ⟨A, -C, n, n₁, hA, neg_ne_zero.mpr hC, hgt, ?_, by omega, by omega, by omega,
        by omega, ?_, ?_⟩
      · rw [abs_neg]; exact max_le hAX (by linarith)
      · linarith
      · exact ⟨1, Or.inl rfl, fun s hs ↦ by rw [hs]; ring⟩
  · by_cases hnn₁ : n = n₁
    · subst hnn₁
      have hAC : A - C ≠ 0 := fun h ↦ hne (by rw [sub_eq_zero.mp h])
      refine Or.inl ⟨A - C, B, n, m, hAC, hB, hmn, max_le hACX (by linarith),
        by omega, by omega, by omega, by omega, ?_, ?_⟩
      · linear_combination heq
      · exact ⟨1, Or.inl rfl, fun _ _ ↦ by ring⟩
    · by_cases hmn₁ : m = n₁
      · subst hmn₁
        have hBC : B - C ≠ 0 := by
          intro h0
          rw [sub_eq_zero.mp h0] at heq
          have hAUn : A * lucasSeqInt r (-1) n = 0 := by linarith
          rcases mul_eq_zero.mp hAUn with rfl | hUn0
          · exact hA rfl
          · exact (lucasSeqInt_neg_one_pos hr (by omega : 1 ≤ n)).ne' hUn0
        refine Or.inl ⟨A, B - C, n, m, hA, hBC, hmn, ?_, by omega, by omega, by omega, by omega,
          ?_, ?_⟩
        · have hsub : |B - C| ≤ 2 * X := (abs_sub B C).trans (by linarith)
          exact max_le hAX hsub
        · linear_combination heq
        · exact ⟨1, Or.inl rfl, fun _ _ ↦ by ring⟩
      · obtain ⟨B₁, B₂, B₃, k₁, k₂, k₃, hkmin, hk32, hk21, _, hk1_max, hn_mem, hm_mem, hn1_mem,
            hB₁, hB₂, hB₃, hmaxB, hsum⟩ :=
          sort_three_distinct_lucas (Nat.ne_of_gt hmn) hnn₁ hmn₁ hA hB (neg_ne_zero.mpr hC)
        have hk1_eq : k₁ = max n n₁ := by
          rw [hk1_max]
          rcases le_total m n₁ with h | h
          · rw [Nat.max_eq_right h]
          · rw [Nat.max_eq_left h, Nat.max_eq_left hmn.le, Nat.max_eq_left (h.trans hmn.le)]
        have hk3_pos : 0 < k₃ :=
          lt_of_lt_of_le (lt_min (Nat.zero_lt_of_lt hmn) (lt_min hm_pos hn₁_pos)) hkmin
        have hmaxB' : max |B₁| (max |B₂| |B₃|) ≤ 2 * X := by
          rw [abs_neg] at hmaxB
          exact hmaxB.trans (max_le hAX (max_le (by linarith) (by linarith)))
        refine Or.inr ⟨B₁, B₂, B₃, 0, k₁, k₂, k₃, 0, ?_, hk1_eq,
          mem_three_to_four hn_mem, mem_three_to_four hm_mem, mem_three_to_four hn1_mem,
          Or.inr (Or.inr (Or.inr rfl)), coeffMax_three_zero_le_two_mul hX0 hmaxB',
          fun _ ↦ rfl, hk3_pos, hk32, ?_⟩
        · refine ⟨Nat.zero_le k₃, hk32.le, hk21, hB₁, hB₂, hB₃, ?_⟩
          rw [zero_mul, add_zero, ← hsum (lucasSeqInt r (-1))]
          linear_combination heq
        · intro s _
          calc A * s n + B * s m - C * s n₁
              = A * s n + B * s m + -C * s n₁ := by ring
            _ = B₁ * s k₁ + B₂ * s k₂ + B₃ * s k₃ := hsum s
            _ = B₁ * s k₁ + B₂ * s k₂ + B₃ * s k₃ + 0 * s 0 := by ring

private lemma reduce_four_distinct_pos_form {r A' B' C' D' X : ℤ} {n' m' n₁' m₁' : ℕ}
    (hA' : A' ≠ 0) (hB' : B' ≠ 0) (hC' : C' ≠ 0) (hD' : D' ≠ 0)
    (hm'_pos : 1 ≤ m') (hm'n' : m' < n') (hm₁'_pos : 1 ≤ m₁') (hm₁'n₁' : m₁' < n₁')
    (hn₁'n' : n₁' < n')
    (hA'X : |A'| ≤ X) (hB'X : |B'| ≤ X) (hC'X : |C'| ≤ X) (hD'X : |D'| ≤ X)
    (heq' : A' * lucasSeqInt r (-1) n' + B' * lucasSeqInt r (-1) m' =
      C' * lucasSeqInt r (-1) n₁' + D' * lucasSeqInt r (-1) m₁') :
    (∃ P Q : ℤ, ∃ p q : ℕ,
      P ≠ 0 ∧ Q ≠ 0 ∧ q < p ∧ max |P| |Q| ≤ 2 * X ∧
      p = max n' n₁' ∧ n' ≤ p ∧ m' ≤ p ∧ n₁' ≤ p ∧ m₁' ≤ p ∧
      P * lucasSeqInt r (-1) p + Q * lucasSeqInt r (-1) q = 0 ∧
      ∀ s : ℕ → ℤ, s 0 = 0 →
        A' * s n' + B' * s m' - C' * s n₁' - D' * s m₁' = P * s p + Q * s q) ∨
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ k₁ k₂ k₃ k₄ : ℕ,
      SortedFourTermLucasEq r A₁ A₂ A₃ A₄ k₁ k₂ k₃ k₄ ∧
      k₁ = max n' n₁' ∧
      (n' = k₁ ∨ n' = k₂ ∨ n' = k₃ ∨ n' = k₄) ∧
      (m' = k₁ ∨ m' = k₂ ∨ m' = k₃ ∨ m' = k₄) ∧
      (n₁' = k₁ ∨ n₁' = k₂ ∨ n₁' = k₃ ∨ n₁' = k₄) ∧
      (m₁' = k₁ ∨ m₁' = k₂ ∨ m₁' = k₃ ∨ m₁' = k₄) ∧
      coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧ (A₄ = 0 → k₄ = 0) ∧
      k₄ < k₃ ∧ k₃ < k₂ ∧
      ∀ s : ℕ → ℤ, s 0 = 0 →
        A' * s n' + B' * s m' - C' * s n₁' - D' * s m₁' =
          A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄) := by
  have hX0 : 0 ≤ X := (abs_nonneg A').trans hA'X
  have hn'_eq_max : n' = max n' n₁' := (Nat.max_eq_left hn₁'n'.le).symm
  by_cases hmn₁' : m' = n₁'
  · subst hmn₁'
    by_cases hBC' : B' - C' = 0
    · have hBC'_eq : B' = C' := sub_eq_zero.mp hBC'
      subst hBC'_eq
      refine Or.inl ⟨A', -D', n', m₁', hA', neg_ne_zero.mpr hD', hm₁'n₁'.trans hn₁'n', ?_,
        hn'_eq_max, le_rfl, hn₁'n'.le, hn₁'n'.le, (hm₁'n₁'.trans hn₁'n').le, ?_,
        fun _ _ ↦ by ring⟩
      · rw [abs_neg]; exact max_le (by linarith) (by linarith)
      · linear_combination heq'
    · refine Or.inr ⟨A', B' - C', -D', 0, n', m', m₁', 0, ?_, hn'_eq_max,
        Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        ?_, fun _ ↦ rfl, hm₁'_pos, hm₁'n₁', fun _ _ ↦ by ring⟩
      · refine ⟨Nat.zero_le m₁', hm₁'n₁'.le, hm'n', hA', hBC', neg_ne_zero.mpr hD', ?_⟩
        rw [zero_mul, add_zero]; linear_combination heq'
      · rw [coeffMax_def, abs_zero]
        have hsub : |B' - C'| ≤ 2 * X := (abs_sub B' C').trans (by linarith)
        rw [abs_neg]
        exact max_le (max_le (by linarith) hsub) (max_le (by linarith) (by linarith))
  · by_cases hmm₁' : m' = m₁'
    · subst hmm₁'
      by_cases hBD' : B' - D' = 0
      · have hBD'_eq : B' = D' := sub_eq_zero.mp hBD'
        subst hBD'_eq
        refine Or.inl ⟨A', -C', n', n₁', hA', neg_ne_zero.mpr hC', hn₁'n', ?_,
          hn'_eq_max, le_rfl, (hm₁'n₁'.trans hn₁'n').le, hn₁'n'.le,
          (hm₁'n₁'.trans hn₁'n').le, ?_, fun _ _ ↦ by ring⟩
        · rw [abs_neg]; exact max_le (by linarith) (by linarith)
        · linear_combination heq'
      · refine Or.inr ⟨A', -C', B' - D', 0, n', n₁', m', 0, ?_, hn'_eq_max,
          Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
          Or.inr (Or.inr (Or.inl rfl)), ?_, fun _ ↦ rfl, hm'_pos, hm₁'n₁', fun _ _ ↦ by ring⟩
        · refine ⟨Nat.zero_le m', hm₁'n₁'.le, hn₁'n', hA', neg_ne_zero.mpr hC', hBD', ?_⟩
          rw [zero_mul, add_zero]; linear_combination heq'
        · rw [coeffMax_def, abs_zero]
          have hsub : |B' - D'| ≤ 2 * X := (abs_sub B' D').trans (by linarith)
          rw [abs_neg]
          exact max_le (max_le (by linarith) (by linarith)) (max_le hsub (by linarith))
    · obtain ⟨E₂, E₃, E₄, k₂, k₃, k₄, _, hk43, hk32, hk2_max, _, hm'_mem, hn1'_mem, hm1'_mem,
          hE₂, hE₃, hE₄, hmaxE, hsum⟩ :=
        sort_three_distinct_lucas hmn₁' hmm₁' (Nat.ne_of_gt hm₁'n₁')
          hB' (neg_ne_zero.mpr hC') (neg_ne_zero.mpr hD')
      have hk2_lt_n' : k₂ < n' := lt_of_le_of_lt hk2_max (max_lt hm'n' (max_lt hn₁'n'
        (hm₁'n₁'.trans hn₁'n')))
      refine Or.inr ⟨A', E₂, E₃, E₄, n', k₂, k₃, k₄, ?_, hn'_eq_max,
        Or.inl rfl, Or.inr hm'_mem, Or.inr hn1'_mem, Or.inr hm1'_mem, ?_,
        fun h0 ↦ absurd h0 hE₄, hk43, hk32, ?_⟩
      · refine ⟨hk43.le, hk32.le, hk2_lt_n', hA', hE₂, hE₃, ?_⟩
        calc A' * lucasSeqInt r (-1) n' + E₂ * lucasSeqInt r (-1) k₂ +
                E₃ * lucasSeqInt r (-1) k₃ + E₄ * lucasSeqInt r (-1) k₄
            = A' * lucasSeqInt r (-1) n' +
                (E₂ * lucasSeqInt r (-1) k₂ + E₃ * lucasSeqInt r (-1) k₃ +
                  E₄ * lucasSeqInt r (-1) k₄) := by ring
          _ = A' * lucasSeqInt r (-1) n' +
                (B' * lucasSeqInt r (-1) m' + -C' * lucasSeqInt r (-1) n₁' +
                  -D' * lucasSeqInt r (-1) m₁') := by rw [← hsum (lucasSeqInt r (-1))]
          _ = 0 := by linear_combination heq'
      · rw [coeffMax_def]
        have hmaxE' : max |E₂| (max |E₃| |E₄|) ≤ X := by
          rw [abs_neg, abs_neg] at hmaxE
          exact hmaxE.trans (max_le hB'X (max_le hC'X hD'X))
        have hE2X : |E₂| ≤ X := (le_max_left _ _).trans hmaxE'
        have hE3X : |E₃| ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hmaxE')
        have hE4X : |E₄| ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hmaxE')
        exact max_le (max_le (by linarith) (by linarith))
          (max_le (by linarith) (by linarith))
      · intro s _
        calc A' * s n' + B' * s m' - C' * s n₁' - D' * s m₁'
            = A' * s n' + (B' * s m' + -C' * s n₁' + -D' * s m₁') := by ring
          _ = A' * s n' + (E₂ * s k₂ + E₃ * s k₃ + E₄ * s k₄) := by rw [hsum s]
          _ = A' * s n' + E₂ * s k₂ + E₃ * s k₃ + E₄ * s k₄ := by ring

private lemma reduce_equal_leading_form {r A B C D X : ℤ} {n m m₁ : ℕ} (hr : 1 ≤ r)
    (hB : B ≠ 0) (hD : D ≠ 0) (hm_pos : 1 ≤ m) (hmn : m < n) (hm₁_pos : 1 ≤ m₁) (hm₁n : m₁ < n)
    (hAC : A - C ≠ 0) (hBX : |B| ≤ X) (hDX : |D| ≤ X) (hACX : |A - C| ≤ 2 * X)
    (hmain' : (A - C) * lucasSeqInt r (-1) n + B * lucasSeqInt r (-1) m =
      D * lucasSeqInt r (-1) m₁) :
    (∃ P Q : ℤ, ∃ p q : ℕ,
      P ≠ 0 ∧ Q ≠ 0 ∧ q < p ∧ max |P| |Q| ≤ 2 * X ∧
      p = n ∧ m ≤ p ∧ m₁ ≤ p ∧
      P * lucasSeqInt r (-1) p + Q * lucasSeqInt r (-1) q = 0 ∧
      ∀ s : ℕ → ℤ, s 0 = 0 →
        (A - C) * s n + B * s m - D * s m₁ = P * s p + Q * s q) ∨
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ k₁ k₂ k₃ k₄ : ℕ,
      SortedFourTermLucasEq r A₁ A₂ A₃ A₄ k₁ k₂ k₃ k₄ ∧
      k₁ = n ∧
      (n = k₁ ∨ n = k₂ ∨ n = k₃ ∨ n = k₄) ∧
      (m = k₁ ∨ m = k₂ ∨ m = k₃ ∨ m = k₄) ∧
      (m₁ = k₁ ∨ m₁ = k₂ ∨ m₁ = k₃ ∨ m₁ = k₄) ∧
      coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧ (A₄ = 0 → k₄ = 0) ∧
      k₄ < k₃ ∧ k₃ < k₂ ∧
      ∀ s : ℕ → ℤ, s 0 = 0 →
        (A - C) * s n + B * s m - D * s m₁ =
          A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄) := by
  have hX0 : 0 ≤ X := (abs_nonneg B).trans hBX
  by_cases hmm₁ : m = m₁
  · subst hmm₁
    have hBD : B - D ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at hmain'
      have hACUn : (A - C) * lucasSeqInt r (-1) n = 0 := by linarith
      rcases mul_eq_zero.mp hACUn with h1 | hUn0
      · exact hAC h1
      · exact (lucasSeqInt_neg_one_pos hr (hm_pos.trans hmn.le)).ne' hUn0
    refine Or.inl ⟨A - C, B - D, n, m, hAC, hBD, hmn, ?_, rfl, hmn.le, hm₁n.le, ?_,
      fun _ _ ↦ by ring⟩
    · exact max_le hACX ((abs_sub B D).trans (by linarith))
    · linear_combination hmain'
  · obtain ⟨B₁, B₂, B₃, k₁, k₂, k₃, hkmin, hk32, hk21, _, hk1_max, hn_mem, hm_mem, hm1_mem,
        hB₁, hB₂, hB₃, hmaxB, hsum⟩ :=
      sort_three_distinct_lucas (Nat.ne_of_gt hmn) (Nat.ne_of_gt hm₁n) hmm₁
        hAC hB (neg_ne_zero.mpr hD)
    have hk1_eq : k₁ = n := by
      rw [hk1_max, Nat.max_eq_left (max_le hmn.le hm₁n.le)]
    have hk3_pos : 0 < k₃ :=
      lt_of_lt_of_le (lt_min (Nat.zero_lt_of_lt hmn) (lt_min hm_pos hm₁_pos)) hkmin
    have hmaxB' : max |B₁| (max |B₂| |B₃|) ≤ 2 * X := by
      rw [abs_neg] at hmaxB
      exact hmaxB.trans (max_le hACX (max_le (by linarith) (by linarith)))
    refine Or.inr ⟨B₁, B₂, B₃, 0, k₁, k₂, k₃, 0, ?_, hk1_eq,
      mem_three_to_four hn_mem, mem_three_to_four hm_mem, mem_three_to_four hm1_mem,
      coeffMax_three_zero_le_two_mul hX0 hmaxB', fun _ ↦ rfl, hk3_pos, hk32, ?_⟩
    · refine ⟨Nat.zero_le k₃, hk32.le, hk21, hB₁, hB₂, hB₃, ?_⟩
      rw [zero_mul, add_zero, ← hsum (lucasSeqInt r (-1))]
      linear_combination hmain'
    · intro s _
      calc (A - C) * s n + B * s m - D * s m₁
          = (A - C) * s n + B * s m + -D * s m₁ := by ring
        _ = B₁ * s k₁ + B₂ * s k₂ + B₃ * s k₃ := hsum s
        _ = B₁ * s k₁ + B₂ * s k₂ + B₃ * s k₃ + 0 * s 0 := by ring

/-- Reduction of Eq. (7) (`LucasPillaiEquation`) to either a two-term homogeneous
equation $A' U_{n'} + B' U_{m'} = 0$ with $\max\{|A'|, |B'|\} \le 2 X$ and
$n' = \max\{n, n_1^{\mathrm{act}}\}$ or a sorted four-term equation
$A_1 U_{k_1} + A_2 U_{k_2} + A_3 U_{k_3} + A_4 U_{k_4} = 0$ covering all active input indices with
$\mathrm{coeffMax}(A_1, A_2, A_3, A_4) \le 2 X$, $A_4 = 0 \to k_4 = 0$, strict lower-index
ordering $k_4 < k_3 < k_2$, and the signed universal linear-combination identity over arbitrary
functions $s : \mathbb{N} \to \mathbb{Z}$ with $s(0) = 0$. -/
theorem exists_twoTerm_or_sortedFourTerm_of_lucasPillaiEquation {r A B C D : ℤ} {n m n₁ m₁ : ℕ}
    (hr : 1 ≤ r) (hA : A ≠ 0) (hB : B ≠ 0) (hCD : C = 0 → D = 0)
    (heq : LucasPillaiEquation r A B C D n m n₁ m₁) :
    (∃ A' B' : ℤ, ∃ n' m' : ℕ,
      A' ≠ 0 ∧ B' ≠ 0 ∧ m' < n' ∧ max |A'| |B'| ≤ 2 * coeffMax A B C D ∧
      n' = max n (if C = 0 then 0 else n₁) ∧
      n ≤ n' ∧ m ≤ n' ∧
      (if C = 0 then 0 else n₁) ≤ n' ∧
      (if D = 0 then 0 else m₁) ≤ n' ∧
      A' * lucasSeqInt r (-1) n' + B' * lucasSeqInt r (-1) m' = 0 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ s : ℕ → ℤ, s 0 = 0 →
          ε * (A * s n + B * s m - C * s n₁ - D * s m₁) = A' * s n' + B' * s m') ∨
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ k₁ k₂ k₃ k₄ : ℕ,
      SortedFourTermLucasEq r A₁ A₂ A₃ A₄ k₁ k₂ k₃ k₄ ∧
      CoversActiveIndices C D n m n₁ m₁ k₁ k₂ k₃ k₄ ∧
      coeffMax A₁ A₂ A₃ A₄ ≤ 2 * coeffMax A B C D ∧
      (A₄ = 0 → k₄ = 0) ∧
      k₄ < k₃ ∧ k₃ < k₂ ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ s : ℕ → ℤ, s 0 = 0 →
          ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
            A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄) := by
  set X : ℤ := coeffMax A B C D
  have hX0 : 0 ≤ X := coeffMax_nonneg A B C D
  have hAX : |A| ≤ X := abs_first_le_coeffMax A B C D
  have hBX : |B| ≤ X := abs_second_le_coeffMax A B C D
  have hCX : |C| ≤ X := abs_third_le_coeffMax A B C D
  have hDX : |D| ≤ X := abs_fourth_le_coeffMax A B C D
  rcases heq with ⟨hmn, hm₁n₁, hne, hmain⟩
  by_cases hC0 : C = 0
  · have hD0 : D = 0 := hCD hC0
    subst hC0; subst hD0
    rw [zero_mul, zero_mul, add_zero] at hmain
    refine Or.inl ⟨A, B, n, m, hA, hB, hmn, ?_, by simp, le_rfl, hmn.le, by simp, by simp,
      hmain, ⟨1, Or.inl rfl, fun _ _ ↦ by ring⟩⟩
    exact max_le (by linarith) (by linarith)
  · by_cases hDm₁ : D = 0 ∨ m₁ = 0
    · have hRHS : C * lucasSeqInt r (-1) n₁ + D * lucasSeqInt r (-1) m₁ =
          C * lucasSeqInt r (-1) n₁ := by
        rcases hDm₁ with rfl | rfl <;> simp
      have hDm1_act : (if D = 0 then 0 else m₁) = 0 := by
        rcases hDm₁ with rfl | rfl <;> simp
      rw [hRHS] at hmain
      rcases reduce_three_term_form hr hA hB hC0 hmn (by omega) hne hmain
          (by linarith) (abs_sub_le_two_mul_coeffMax A B C D) hBX hCX with
          ⟨A', B', n', m', hA', hB', hmn', hmax', hn'_eq, hn_le, hm_le, hn1_le, heq',
            ε, hε, hs_eq⟩ |
          ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs', hk1_eq, hn_mem, hm_mem, hn1_mem, h0_mem,
            hmax', hA4', hk43, hk32, hs_eq⟩
      · refine Or.inl ⟨A', B', n', m', hA', hB', hmn', hmax', ?_, hn_le, hm_le, ?_, ?_, heq',
          ε, hε, ?_⟩
        · simpa [hC0] using hn'_eq
        · simpa [hC0] using hn1_le
        · simp [hDm1_act]
        · intro s hs
          have hDs : D * s m₁ = 0 := by
            rcases hDm₁ with rfl | rfl
            · exact zero_mul _
            · rw [hs, mul_zero]
          calc ε * (A * s n + B * s m - C * s n₁ - D * s m₁)
              = ε * (A * s n + B * s m - C * s n₁) := by rw [hDs, sub_zero]
            _ = A' * s n' + B' * s m' := hs_eq s hs
      · refine Or.inr ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs',
          ⟨by simpa [hC0] using hk1_eq, hn_mem, hm_mem, by simpa [hC0] using hn1_mem,
            by simpa [hDm1_act] using h0_mem⟩, hmax', hA4', hk43, hk32, 1, Or.inl rfl, ?_⟩
        intro s hs
        have hDs : D * s m₁ = 0 := by
          rcases hDm₁ with rfl | rfl
          · exact zero_mul _
          · rw [hs, mul_zero]
        rw [one_mul, hDs, sub_zero]
        exact hs_eq s hs
    · push Not at hDm₁
      rcases hDm₁ with ⟨hD0, hm₁_ne⟩
      have hm₁_pos : 1 ≤ m₁ := Nat.pos_of_ne_zero hm₁_ne
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · subst hm0
        have hmain' : C * lucasSeqInt r (-1) n₁ + D * lucasSeqInt r (-1) m₁ =
            A * lucasSeqInt r (-1) n := by
          rw [lucasSeqInt_zero, mul_zero, add_zero] at hmain
          exact hmain.symm
        rcases reduce_three_term_form hr hC0 hD0 hA hm₁n₁ (by omega) hne.symm hmain'
            (by linarith) ((abs_sub C A).trans (by linarith)) hDX hAX with
            ⟨A', B', n', m', hA', hB', hmn', hmax', hn'_eq, hn1_le, hm1_le, hn_le, heq',
              ε, hε, hs_eq⟩ |
            ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs', hk1_eq, hn1_mem, hm1_mem, hn_mem, h0_mem,
              hmax', hA4', hk43, hk32, hs_eq⟩
        · refine Or.inl ⟨A', B', n', m', hA', hB', hmn', hmax', ?_, hn_le, Nat.zero_le n',
            ?_, ?_, heq', -ε, ?_, ?_⟩
          · rw [ite_eq_right hC0, Nat.max_comm]; exact hn'_eq
          · simpa [hC0] using hn1_le
          · simpa [hD0] using hm1_le
          · rcases hε with rfl | rfl <;> decide
          · intro s hs
            calc (-ε) * (A * s n + B * s 0 - C * s n₁ - D * s m₁)
                = ε * (C * s n₁ + D * s m₁ - A * s n) := by rw [hs]; ring
              _ = A' * s n' + B' * s m' := hs_eq s hs
        · refine Or.inr ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs',
            ⟨by rw [ite_eq_right hC0, Nat.max_comm]; exact hk1_eq, hn_mem, h0_mem,
              by simpa [hC0] using hn1_mem, by simpa [hD0] using hm1_mem⟩,
            hmax', hA4', hk43, hk32, -1, Or.inr rfl, ?_⟩
          intro s hs
          calc (-1 : ℤ) * (A * s n + B * s 0 - C * s n₁ - D * s m₁)
              = C * s n₁ + D * s m₁ - A * s n := by rw [hs]; ring
            _ = A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄ := hs_eq s hs
      · by_cases hnn₁ : n = n₁
        · subst hnn₁
          have hAC : A - C ≠ 0 := fun h ↦ hne (by rw [sub_eq_zero.mp h])
          have hmain' : (A - C) * lucasSeqInt r (-1) n + B * lucasSeqInt r (-1) m =
              D * lucasSeqInt r (-1) m₁ := by linear_combination hmain
          rcases reduce_equal_leading_form hr hB hD0 hm_pos hmn hm₁_pos hm₁n₁ hAC hBX hDX
              (abs_sub_le_two_mul_coeffMax A B C D) hmain' with
              ⟨P, Q, p, q, hP, hQ, hqp, hmax', hp_eq, hm_le, hm1_le, heq', hs_eq⟩ |
              ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs', hk1_eq, hn_mem, hm_mem, hm1_mem,
                hmax', hA4', hk43, hk32, hs_eq⟩
          · refine Or.inl ⟨P, Q, p, q, hP, hQ, hqp, hmax', ?_, by omega, hm_le,
              by simp [hC0, hp_eq], by simp [hD0, hm1_le], heq', 1, Or.inl rfl, ?_⟩
            · simp [hC0, hp_eq]
            · intro s hs
              calc (1 : ℤ) * (A * s n + B * s m - C * s n - D * s m₁)
                  = (A - C) * s n + B * s m - D * s m₁ := by ring
                _ = P * s p + Q * s q := hs_eq s hs
          · refine Or.inr ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs',
              ⟨by simp [hC0, hk1_eq], hn_mem, hm_mem,
                by simpa [hC0] using hn_mem, by simpa [hD0] using hm1_mem⟩,
              hmax', hA4', hk43, hk32, 1, Or.inl rfl, ?_⟩
            intro s hs
            calc (1 : ℤ) * (A * s n + B * s m - C * s n - D * s m₁)
                = (A - C) * s n + B * s m - D * s m₁ := by ring
              _ = A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄ := hs_eq s hs
        · rcases lt_trichotomy n₁ n with hn₁_lt | rfl | hn_lt
          · rcases reduce_four_distinct_pos_form hA hB hC0 hD0 hm_pos hmn (by omega) hm₁n₁ hn₁_lt
                hAX hBX hCX hDX hmain with
                ⟨P, Q, p, q, hP, hQ, hqp, hmax', hp_eq, hn_le, hm_le, hn1_le, hm1_le, heq',
                  hs_eq⟩ |
                ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs', hk1_eq, hn_mem, hm_mem, hn1_mem, hm1_mem,
                  hmax', hA4', hk43, hk32, hs_eq⟩
            · refine Or.inl ⟨P, Q, p, q, hP, hQ, hqp, hmax', ?_, hn_le, hm_le,
                by simpa [hC0] using hn1_le, by simpa [hD0] using hm1_le, heq',
                1, Or.inl rfl, fun s hs ↦ by rw [one_mul]; exact hs_eq s hs⟩
              · simpa [hC0] using hp_eq
            · refine Or.inr ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs',
                ⟨by simpa [hC0] using hk1_eq, hn_mem, hm_mem,
                  by simpa [hC0] using hn1_mem, by simpa [hD0] using hm1_mem⟩,
                hmax', hA4', hk43, hk32, 1, Or.inl rfl,
                fun s hs ↦ by rw [one_mul]; exact hs_eq s hs⟩
          · exact absurd rfl hnn₁
          · rcases reduce_four_distinct_pos_form hC0 hD0 hA hB hm₁_pos hm₁n₁ (by omega) hmn hn_lt
                hCX hDX hAX hBX hmain.symm with
                ⟨P, Q, p, q, hP, hQ, hqp, hmax', hp_eq, hn1_le, hm1_le, hn_le, hm_le, heq',
                  hs_eq⟩ |
                ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs', hk1_eq, hn1_mem, hm1_mem, hn_mem, hm_mem,
                  hmax', hA4', hk43, hk32, hs_eq⟩
            · refine Or.inl ⟨P, Q, p, q, hP, hQ, hqp, hmax', ?_, hn_le, hm_le,
                by simpa [hC0] using hn1_le, by simpa [hD0] using hm1_le, heq',
                -1, Or.inr rfl, ?_⟩
              · rw [ite_eq_right hC0, Nat.max_comm]; exact hp_eq
              · intro s hs
                calc (-1 : ℤ) * (A * s n + B * s m - C * s n₁ - D * s m₁)
                    = C * s n₁ + D * s m₁ - A * s n - B * s m := by ring
                  _ = P * s p + Q * s q := hs_eq s hs
            · refine Or.inr ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs',
                ⟨by rw [ite_eq_right hC0, Nat.max_comm]; exact hk1_eq, hn_mem, hm_mem,
                  by simpa [hC0] using hn1_mem, by simpa [hD0] using hm1_mem⟩,
                hmax', hA4', hk43, hk32, -1, Or.inr rfl, ?_⟩
              intro s hs
              calc (-1 : ℤ) * (A * s n + B * s m - C * s n₁ - D * s m₁)
                  = C * s n₁ + D * s m₁ - A * s n - B * s m := by ring
                _ = A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄ := hs_eq s hs

/-- **Theorem 2** (Ddamulira, Luca, Tichy, `arXiv:2105.01569v2`, repaired with $C = 0 \to D = 0$):
if $r \ge 1$, $A \ne 0$, $B \ne 0$, $C = 0 \to D = 0$, and
$A U_n(r) + B U_m(r) = C U_{n_1}(r) + D U_{m_1}(r)$ with $n > m \ge 0$, $n_1 > m_1 \ge 0$, and
$A U_n(r) \ne C U_{n_1}(r)$, then $r < 14 X$ where $X = \max\{|A|, |B|, |C|, |D|\}$. -/
theorem parameter_bound_lt_fourteen_mul {r A B C D : ℤ} {n m n₁ m₁ : ℕ} (hr : 1 ≤ r)
    (hA : A ≠ 0) (hB : B ≠ 0) (hCD : C = 0 → D = 0)
    (heq : LucasPillaiEquation r A B C D n m n₁ m₁) :
    r < 14 * coeffMax A B C D := by
  set X : ℤ := coeffMax A B C D
  have hX1 : 1 ≤ X := one_le_coeffMax_of_first_ne_zero B C D hA
  rcases exists_twoTerm_or_sortedFourTerm_of_lucasPillaiEquation hr hA hB hCD heq with
      ⟨A', B', n', m', hA', hB', hmn', hmax', _, _, _, _, _, heq', _⟩ |
      ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs', _, _, _, _, _, _⟩
  · obtain ⟨_, hr_le, _⟩ := two_term_lucas_eq_bounds hr hA' hB' hmn' heq'
    linarith
  · obtain ⟨_, hr_lt, _⟩ := sortedFourTermLucasEq_rpow_gap_lt hr hs'
    linarith

/-- **Sharp Theorem 2** (Ddamulira, Luca, Tichy, `arXiv:2105.01569v2`, repaired with the sharp
non-degeneracy condition $C = 0 \to D = 0 \vee m \ne 0 \vee n \ne m_1$): if $r \ge 1$,
$A \ne 0$, $B \ne 0$, $C = 0 \to D = 0 \vee m \ne 0 \vee n \ne m_1$, and
$A U_n(r) + B U_m(r) = C U_{n_1}(r) + D U_{m_1}(r)$ with $n > m \ge 0$, $n_1 > m_1 \ge 0$, and
$A U_n(r) \ne C U_{n_1}(r)$, then $r < 14 X$ where $X = \max\{|A|, |B|, |C|, |D|\}$. -/
theorem parameter_bound_lt_fourteen_mul_sharp {r A B C D : ℤ} {n m n₁ m₁ : ℕ} (hr : 1 ≤ r)
    (hA : A ≠ 0) (hB : B ≠ 0) (hnd : C = 0 → D = 0 ∨ m ≠ 0 ∨ n ≠ m₁)
    (heq : LucasPillaiEquation r A B C D n m n₁ m₁) :
    r < 14 * coeffMax A B C D := by
  by_cases hC0 : C = 0
  · subst hC0
    by_cases hD0 : D = 0
    · exact parameter_bound_lt_fourteen_mul hr hA hB (fun _ ↦ hD0) heq
    · rcases heq with ⟨hmn, hm₁n₁, hne, hmain⟩
      have hX_pos : 1 ≤ coeffMax A B 0 D := one_le_coeffMax_of_first_ne_zero B 0 D hA
      rcases Nat.eq_zero_or_pos m₁ with hm₁0 | hm₁_pos
      · subst hm₁0
        have heq0 : LucasPillaiEquation r A B 0 0 n m n₁ 0 := by
          refine ⟨hmn, hm₁n₁, hne, ?_⟩
          simp only [lucasSeqInt_zero, mul_zero, add_zero] at hmain ⊢
          exact hmain
        have hlt := parameter_bound_lt_fourteen_mul hr hA hB (fun _ ↦ rfl) heq0
        have hle : coeffMax A B 0 0 ≤ coeffMax A B 0 D := by
          simp only [coeffMax_def, abs_zero, max_self]
          exact max_le_max_left _ (le_max_left (0 : ℤ) |D|)
        linarith
      · by_cases hm0 : m = 0
        · subst hm0
          have hnn₁ : n ≠ m₁ := by
            rcases hnd rfl with h | h | h
            · exact absurd h hD0
            · exact absurd rfl h
            · exact h
          have hmain' : A * lucasSeqInt r (-1) n + (-D) * lucasSeqInt r (-1) m₁ = 0 := by
            simp only [lucasSeqInt_zero, mul_zero, add_zero, zero_mul, zero_add] at hmain
            linear_combination hmain
          have hAD : max |A| |-D| ≤ coeffMax A B 0 D := by
            rw [abs_neg]
            exact max_le (abs_first_le_coeffMax A B 0 D) (abs_fourth_le_coeffMax A B 0 D)
          rcases lt_trichotomy m₁ n with hm₁n | rfl | hnm₁
          · obtain ⟨_, hr_le, _⟩ :=
              two_term_lucas_eq_bounds hr hA (neg_ne_zero.mpr hD0) hm₁n hmain'
            linarith
          · exact absurd rfl hnn₁
          · have hmain'' : (-D) * lucasSeqInt r (-1) m₁ + A * lucasSeqInt r (-1) n = 0 := by
              linear_combination hmain'
            obtain ⟨_, hr_le, _⟩ :=
              two_term_lucas_eq_bounds hr (neg_ne_zero.mpr hD0) hA hnm₁ hmain''
            rw [max_comm] at hAD
            linarith
        · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
          have hne' : A * lucasSeqInt r (-1) n ≠ D * lucasSeqInt r (-1) m₁ := by
            intro heqAD
            rw [zero_mul, zero_add, heqAD] at hmain
            have hBUm : B * lucasSeqInt r (-1) m = 0 := by linarith
            rcases mul_eq_zero.mp hBUm with rfl | hUm0
            · exact hB rfl
            · exact (lucasSeqInt_neg_one_pos hr hm_pos).ne' hUm0
          have heq' : LucasPillaiEquation r A B D 0 n m m₁ 0 := by
            refine ⟨hmn, hm₁_pos, hne', ?_⟩
            rw [zero_mul, zero_add] at hmain
            rw [lucasSeqInt_zero, mul_zero, add_zero]
            exact hmain
          have hlt := parameter_bound_lt_fourteen_mul hr hA hB (fun _ ↦ rfl) heq'
          have heq_max : coeffMax A B D 0 = coeffMax A B 0 D := by
            simp only [coeffMax_def, max_comm |D| |0|]
          linarith
  · exact parameter_bound_lt_fourteen_mul hr hA hB (fun h ↦ absurd h hC0) heq

/-- Unconditional non-degenerate witness for the joint hypotheses of
`parameter_bound_lt_fourteen_mul`: $(r, A, B, C, D) = (1, 2, 1, 1, 1)$ and
$(n, m, n_1, m_1) = (4, 1, 5, 3)$, representing $2 F_4 + 1 F_1 = 7 = 1 F_5 + 1 F_3$. -/
theorem parameter_bound_nonvacuous :
    ∃ (r A B C D : ℤ) (n m n₁ m₁ : ℕ),
      1 ≤ r ∧ A ≠ 0 ∧ B ≠ 0 ∧ (C = 0 → D = 0) ∧
      LucasPillaiEquation r A B C D n m n₁ m₁ ∧
      r < 14 * coeffMax A B C D := by
  refine ⟨1, 2, 1, 1, 1, 4, 1, 5, 3, le_rfl, by norm_num, by norm_num, by omega,
    ⟨by omega, by omega, ?_, ?_⟩, ?_⟩
  · simp only [lucasSeqInt_one_neg_one]
    decide
  · simp only [lucasSeqInt_one_neg_one]
    decide
  · simp only [coeffMax_def]
    decide

/-- Unconditional non-degenerate witness for `SortedFourTermLucasEq` with all four coefficients
nonzero and strictly decreasing indices $n_4 < n_3 < n_2 < n_1$:
$(r, A_1, A_2, A_3, A_4) = (1, 1, -1, -1, -1)$ and $(n_1, n_2, n_3, n_4) = (5, 4, 2, 1)$,
representing $F_5 - F_4 - F_2 - F_1 = 0$. -/
theorem sortedFourTermLucasEq_nonvacuous :
    ∃ (r A₁ A₂ A₃ A₄ : ℤ) (n₁ n₂ n₃ n₄ : ℕ),
      1 ≤ r ∧ SortedFourTermLucasEq r A₁ A₂ A₃ A₄ n₁ n₂ n₃ n₄ ∧
      A₄ ≠ 0 ∧ n₄ < n₃ ∧ n₃ < n₂ ∧ n₂ < n₁ := by
  refine ⟨1, 1, -1, -1, -1, 5, 4, 2, 1, le_rfl,
    ⟨by omega, by omega, by omega, by norm_num, by norm_num, by norm_num, ?_⟩,
    by norm_num, by omega, by omega, by omega⟩
  simp only [lucasSeqInt_one_neg_one]
  decide

/-- **Theorem 2 unrepaired-hypothesis all-$r$ counterexample family** (`arXiv:2105.01569v2`,
Theorem 2, lines 133–135): without the non-degeneracy hypothesis
$C = 0 \to D = 0 \vee m \ne 0 \vee n \ne m_1$, for every $r \ge 1$ the tuple
$(A, B, C, D) = (1, 1, 0, 1)$, $(n, m, n_1, m_1) = (1, 0, 2, 1)$ satisfies $A B \ne 0$,
Eq. (7) (`1 * U_1(r) + 1 * U_0(r) = 0 * U_2(r) + 1 * U_1(r)` with
`1 * U_1(r) ≠ 0 * U_2(r)`), and `coeffMax 1 1 0 1 = 1`. -/
theorem theorem2_unrepaired_counterexample_all_r (r : ℤ) (hr : 1 ≤ r) :
    LucasPillaiEquation r 1 1 0 1 1 0 2 1 ∧
      (1 : ℤ) * 1 ≠ 0 ∧
      coeffMax 1 1 0 1 = 1 := by
  have hU1_pos : 0 < lucasSeqInt r (-1) 1 := lucasSeqInt_neg_one_pos hr le_rfl
  refine ⟨⟨by omega, by omega, ?_, ?_⟩, by norm_num, ?_⟩
  · rw [zero_mul]
    exact mul_ne_zero one_ne_zero hU1_pos.ne'
  · simp [lucasSeqInt_zero, lucasSeqInt_one]
  · simp [coeffMax_def]

/-- **Theorem 2 unrepaired-hypothesis unboundedness theorem**: without
$C = 0 \to D = 0 \vee m \ne 0 \vee n \ne m_1$, no constant $M$ satisfies $r < M X$ over all
solutions of `LucasPillaiEquation` with $r \ge 1$ and $A B \ne 0$. -/
theorem theorem2_unrepaired_unbounded :
    ¬ ∃ M : ℤ, ∀ (r A B C D : ℤ) (n m n₁ m₁ : ℕ),
      1 ≤ r → A * B ≠ 0 → LucasPillaiEquation r A B C D n m n₁ m₁ →
      r < M * coeffMax A B C D := by
  rintro ⟨M, hM⟩
  set r : ℤ := max 1 M
  obtain ⟨heq, hAB, hmax⟩ := theorem2_unrepaired_counterexample_all_r r (le_max_left 1 M)
  have hlt := hM r 1 1 0 1 1 0 2 1 (le_max_left 1 M) hAB heq
  rw [hmax, mul_one] at hlt
  exact (lt_of_lt_of_le hlt (le_max_right 1 M)).false

/-- **Theorem 2 unrepaired-hypothesis $r = 14$ counterexample** (`arXiv:2105.01569v2`,
Theorem 2, lines 133–135): without the non-degeneracy hypothesis $C = 0 \to D = 0$, the tuple
$(A, B, C, D) = (1, 1, 0, 1)$, $r = 14$, $(n, m, n_1, m_1) = (1, 0, 2, 1)$ satisfies
$A B \ne 0$ and Eq. (7) (`1 * U_1(14) + 1 * U_0(14) = 0 * U_2(14) + 1 * U_1(14)` with
`1 * U_1(14) ≠ 0 * U_2(14)`), while $X = 1$ and $r = 14 \not< 14 = 14 X$. -/
theorem theorem2_unrepaired_counterexample :
    LucasPillaiEquation 14 1 1 0 1 1 0 2 1 ∧
      (1 : ℤ) * 1 ≠ 0 ∧
      ¬ ((14 : ℤ) < 14 * coeffMax 1 1 0 1) := by
  refine ⟨⟨by omega, by omega, ?_, ?_⟩, by norm_num, ?_⟩
  · simp [lucasSeqInt_one]
  · simp [lucasSeqInt_zero, lucasSeqInt_one]
  · simp [coeffMax_def]

/-- Literal disproof of the unrepaired universal statement of Theorem 2 (`arXiv:2105.01569v2`,
lines 133–135) when the $C = 0$ non-degeneracy hypothesis is omitted. -/
theorem theorem2_unrepaired_disproof :
    ¬ ∀ (r A B C D : ℤ) (n m n₁ m₁ : ℕ),
      1 ≤ r → A * B ≠ 0 → LucasPillaiEquation r A B C D n m n₁ m₁ →
      r < 14 * coeffMax A B C D := by
  intro h
  obtain ⟨heq, hAB, hnot⟩ := theorem2_unrepaired_counterexample
  exact hnot (h 14 1 1 0 1 1 0 2 1 (by omega) hAB heq)

end ReductionAndTheorem2

end Papers.arxiv_2105_01569
