module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russelle Guadalupe, "On the $3$-adic
   valuation of the Narayana numbers", arXiv:2112.06187, https://arxiv.org/abs/2112.06187.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_06187.ThreeAdicValuation
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Narayana Numbers That Are Factorials

This module formalizes Section 4 and the Diophantine classification of Russelle Guadalupe's paper
*On the $3$-adic valuation of the Narayana numbers* (`arXiv:2112.06187`) in Lean with standard
axioms. Combining the explicit $3$-adic valuation formula for the Narayana sequence
$\{a_n\}_{n \ge 0}$ with Legendre's bounds on $\nu_3(m!)$ and the exponential lower bound
$\alpha^{n - 3} \le a_n$, we derive logarithmic and finite-box upper bounds ($m \le 68$ and
$n \le 630$ for $m \ge 6$) and prove that the only positive integer solutions to $a_n = m!$ are
$(n, m) \in \{(1, 1), (2, 1), (3, 1), (4, 2), (7, 3)\}$.

## Main declarations

* `Papers.arxiv_2112_06187.exists_delta_padicValNat_three_narayana_le`: for every integer
  $n \ge 1$, there exists $\delta \in \{0, 1, 3, 8\}$ with $\nu_3(a_n) \le \nu_3(n + \delta) + 2$.
* `Papers.arxiv_2112_06187.padicValNat_three_narayana_le_mul_add_six`: for every integer
  $n \ge 1$, $\nu_3(a_n) \le \nu_3(n(n + 1)(n + 3)(n + 8)) + 6$.
* `Papers.arxiv_2112_06187.exists_delta_padicValNat_three_narayana_le_four_mul`: for every
  integer $n \ge 1$, there exists $\delta \in \{0, 1, 3, 8\}$ with
  $\nu_3(a_n) \le 4 \nu_3(n + \delta) + 6$.
* `Papers.arxiv_2112_06187.floor_factorial_bound_le_log_div_log_three`: the logarithmic upper
  bound $\lfloor m / 8 - \lfloor \log m / \log 3 \rfloor / 4 - 7 / 4 \rfloor \le
  \log(n + 8) / \log 3$ whenever $a_n = m!$ with $n, m \ge 1$.
* `Papers.arxiv_2112_06187.factorial_lt_half_pow`: the elementary inequality
  $m! < (m / 2)^m$ for all integers $m \ge 6$.
* `Papers.arxiv_2112_06187.lt_three_add_mul_log_div_log_supergoldenRatio`: the index upper bound
  $n < 3 + m \log(m / 2) / \log \alpha$ whenever $a_n = m!$ with $n \ge 1$ and $m \ge 6$, where
  $\alpha$ is `Real.supergoldenRatio`.
* `Papers.arxiv_2112_06187.narayana_eq_factorial_upper_bounds`: any solution to $a_n = m!$ with
  $n \ge 1$ and $m \ge 6$ satisfies $m \le 68$ and $n \le 630$.
* `Papers.arxiv_2112_06187.narayana_eq_factorial_iff`: complete classification of positive
  integer solutions $(n, m)$ to $a_n = m!$.

## Source correspondence

* Section 4, valuation shift bounds: `exists_delta_padicValNat_three_narayana_le`,
  `padicValNat_three_narayana_le_mul_add_six`,
  `exists_delta_padicValNat_three_narayana_le_four_mul`.
* : `floor_factorial_bound_le_log_div_log_three`.
* Section 4, factorial-exponential bounds and finite box: `factorial_lt_half_pow`,
  `lt_three_add_mul_log_div_log_supergoldenRatio`, `narayana_eq_factorial_upper_bounds`.
* : `narayana_eq_factorial_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_06187

/-! ### 1. Valuation shift bounds and logarithmic inequality -/

private lemma three_pow_padicValNat_dvd {a : ℕ} (ha : a ≠ 0) :
    3 ^ padicValNat 3 a ∣ a := by
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) ha).mpr le_rfl

private lemma padicValNat_three_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat 3 a ≤ padicValNat 3 b := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hab
  conv_rhs => rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hb).mp
    ((three_pow_padicValNat_dvd ha).trans hab)

/-- For every integer $n \ge 1$, there exists $\delta \in \{0, 1, 3, 8\}$ such that
$\nu_3(a_n) \le \nu_3(n + \delta) + 2$. -/
theorem exists_delta_padicValNat_three_narayana_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ δ ∈ ({0, 1, 3, 8} : Finset ℕ),
      padicValNat 3 (narayana n) ≤ padicValNat 3 (n + δ) + 2 := by
  rw [padicValNat_three_narayana hn]
  split_ifs with h8 h24_1 h8_24 h23 h21 h0
  · exact ⟨0, by simp, by omega⟩
  · exact ⟨0, by simp, by omega⟩
  · exact ⟨0, by simp, by omega⟩
  · exact ⟨1, by simp, by omega⟩
  · exact ⟨3, by simp, by omega⟩
  · exact ⟨0, by simp, by simp⟩
  · exact ⟨8, by simp, le_rfl⟩

/-- For every integer $n \ge 1$, the $3$-adic valuation of $a_n$ satisfies
$\nu_3(a_n) \le \nu_3(n(n + 1)(n + 3)(n + 8)) + 6$. -/
theorem padicValNat_three_narayana_le_mul_add_six {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 3 (narayana n) ≤ padicValNat 3 (n * (n + 1) * (n + 3) * (n + 8)) + 6 := by
  obtain ⟨δ, hδ, hle⟩ := exists_delta_padicValNat_three_narayana_le hn
  have hprod_pos : 0 < n * (n + 1) * (n + 3) * (n + 8) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hn (by omega)) (by omega)) (by omega)
  have hdvd : n + δ ∣ n * (n + 1) * (n + 3) * (n + 8) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
    rcases hδ with rfl | rfl | rfl | rfl
    · exact ⟨(n + 1) * (n + 3) * (n + 8), by ring⟩
    · exact ⟨n * (n + 3) * (n + 8), by ring⟩
    · exact ⟨n * (n + 1) * (n + 8), by ring⟩
    · exact ⟨n * (n + 1) * (n + 3), by ring⟩
  have hv_le := padicValNat_three_le_of_dvd hprod_pos.ne' hdvd
  omega

/-- For every integer $n \ge 1$, there exists $\delta \in \{0, 1, 3, 8\}$ such that
$\nu_3(a_n) \le 4 \nu_3(n + \delta) + 6$. -/
theorem exists_delta_padicValNat_three_narayana_le_four_mul {n : ℕ} (hn : 1 ≤ n) :
    ∃ δ ∈ ({0, 1, 3, 8} : Finset ℕ),
      padicValNat 3 (narayana n) ≤ 4 * padicValNat 3 (n + δ) + 6 := by
  obtain ⟨δ, hδ, hle⟩ := exists_delta_padicValNat_three_narayana_le hn
  exact ⟨δ, hδ, by omega⟩

/-- If $n \ge 1$, $m \ge 1$, and $a_n = m!$, then
$\left\lfloor \frac{m}{8} - \frac{1}{4}\left\lfloor \frac{\log m}{\log 3}\right\rfloor -
\frac{7}{4}\right\rfloor \le \frac{\log(n + 8)}{\log 3}$. -/
theorem floor_factorial_bound_le_log_div_log_three {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : narayana n = m.factorial) :
    (⌊(m : ℝ) / 8 - (⌊Real.log (m : ℝ) / Real.log 3⌋ : ℝ) / 4 - 7 / 4⌋ : ℝ) ≤
      Real.log ((n : ℝ) + 8) / Real.log 3 := by
  have hleg := (padicValNat_factorial_bounds hm Nat.prime_three).1
  rw [Nat.cast_ofNat] at hleg
  obtain ⟨δ, hδ, hval⟩ := exists_delta_padicValNat_three_narayana_le_four_mul hn
  rw [h] at hval
  have hval_real : (padicValNat 3 m.factorial : ℝ) ≤ 4 * (padicValNat 3 (n + δ) : ℝ) + 6 := by
    exact_mod_cast hval
  have hlin :
      (m : ℝ) / 8 - (⌊Real.log (m : ℝ) / Real.log 3⌋ : ℝ) / 4 - 7 / 4 ≤
        (padicValNat 3 (n + δ) : ℝ) := by
    linarith
  have hfloor :
      (⌊(m : ℝ) / 8 - (⌊Real.log (m : ℝ) / Real.log 3⌋ : ℝ) / 4 - 7 / 4⌋ : ℝ) ≤
        (padicValNat 3 (n + δ) : ℝ) :=
    (Int.floor_le _).trans hlin
  have hδ_le : δ ≤ 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
    omega
  have hpos : 0 < n + δ := Nat.add_pos_left hn δ
  have hpow_le : 3 ^ padicValNat 3 (n + δ) ≤ n + 8 :=
    (Nat.le_of_dvd hpos (three_pow_padicValNat_dvd hpos.ne')).trans (by omega)
  have hpow_real : ((3 : ℝ) ^ padicValNat 3 (n + δ)) ≤ (n : ℝ) + 8 := by
    exact_mod_cast hpow_le
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_le :
      (padicValNat 3 (n + δ) : ℝ) ≤ Real.log ((n : ℝ) + 8) / Real.log 3 := by
    rw [le_div_iff₀ hlog3, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (by norm_num) _) hpow_real
  exact hfloor.trans hlog_le

/-! ### 2. Factorial growth, dominant-root bound, and finite search box -/

private lemma pow_add_mul_pow_lt_succ_pow (k : ℕ) :
    ∀ j : ℕ, k ^ (j + 2) + (j + 2) * k ^ (j + 1) < (k + 1) ^ (j + 2)
  | 0 => by
    simp only [zero_add, pow_one]
    nlinarith
  | j + 1 => by
    have ih := pow_add_mul_pow_lt_succ_pow k j
    have hmul :
        (k ^ (j + 2) + (j + 2) * k ^ (j + 1)) * (k + 1) < (k + 1) ^ (j + 2) * (k + 1) :=
      Nat.mul_lt_mul_of_pos_right ih (by omega)
    have hlhs :
        k ^ (j + 3) + (j + 3) * k ^ (j + 2) ≤
          (k ^ (j + 2) + (j + 2) * k ^ (j + 1)) * (k + 1) := by
      have hp2 : k ^ (j + 2) = k ^ (j + 1) * k := pow_succ k (j + 1)
      have hp3 : k ^ (j + 3) = k ^ (j + 1) * k ^ 2 := by
        rw [show j + 3 = (j + 1) + 2 by ring, pow_add]
      rw [hp3, hp2]
      nlinarith [Nat.zero_le (k ^ (j + 1))]
    exact hlhs.trans_lt (by simpa [pow_succ] using hmul)

private lemma two_mul_pow_lt_succ_pow {k : ℕ} (hk : 2 ≤ k) :
    2 * k ^ k < (k + 1) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := pow_add_mul_pow_lt_succ_pow (j + 2) j
  have heq : 2 * (j + 2) ^ (j + 2) = (j + 2) ^ (j + 2) + (j + 2) * (j + 2) ^ (j + 1) := by
    rw [pow_succ (j + 2) (j + 1)]
    ring
  exact heq ▸ h

/-- For every integer $m \ge 6$, the factorial $m!$ satisfies $m! < (m / 2)^m$. -/
theorem factorial_lt_half_pow {m : ℕ} (hm : 6 ≤ m) :
    (m.factorial : ℝ) < ((m : ℝ) / 2) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show Nat.factorial 6 = 720 by decide]
    norm_num
  | succ k hk ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep1 :
        ((k : ℝ) + 1) * (k.factorial : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) / 2) ^ k :=
      mul_lt_mul_of_pos_left ih hk_pos
    have hpow_nat : 2 * k ^ k < (k + 1) ^ k := two_mul_pow_lt_succ_pow (by omega)
    have hpow_real : 2 * (k : ℝ) ^ k < ((k : ℝ) + 1) ^ k := by
      exact_mod_cast hpow_nat
    have hstep2 :
        ((k : ℝ) + 1) * ((k : ℝ) / 2) ^ k < (((k : ℝ) + 1) / 2) ^ (k + 1) := by
      rw [div_pow, div_pow, pow_succ ((k : ℝ) + 1) k, pow_succ (2 : ℝ) k]
      have h2pos : (0 : ℝ) < 2 ^ k := by positivity
      rw [show ((k : ℝ) + 1) * ((k : ℝ) ^ k / 2 ^ k) =
            ((k : ℝ) + 1) * (2 * (k : ℝ) ^ k) / (2 ^ k * 2) by field_simp,
        div_lt_div_iff_of_pos_right (by positivity)]
      nlinarith
    exact hstep1.trans hstep2

/-- If $n \ge 1$, $m \ge 6$, and $a_n = m!$, then
$n < 3 + \frac{m \log(m / 2)}{\log \alpha}$, where $\alpha$ is `Real.supergoldenRatio`. -/
theorem lt_three_add_mul_log_div_log_supergoldenRatio {n m : ℕ} (hn : 1 ≤ n) (hm : 6 ≤ m)
    (h : narayana n = m.factorial) :
    (n : ℝ) <
      3 + (m : ℝ) * Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio := by
  have hexp : Real.supergoldenRatio ^ ((n : ℤ) - 3) < ((m : ℝ) / 2) ^ m := by
    have hlow := (narayana_exp_bounds hn).1
    rw [h] at hlow
    exact hlow.trans_lt (factorial_lt_half_pow hm)
  have hα1 : 1 < Real.supergoldenRatio := Real.one_lt_supergoldenRatio
  have hα_pos : 0 < Real.supergoldenRatio := zero_lt_one.trans hα1
  have hlogα : 0 < Real.log Real.supergoldenRatio := Real.log_pos hα1
  have hlog := Real.log_lt_log (zpow_pos hα_pos _) hexp
  rw [Real.log_zpow, Real.log_pow, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at hlog
  have hdiv :
      (n : ℝ) - 3 < (m : ℝ) * Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio :=
    (lt_div_iff₀ hlogα).mpr hlog
  linarith

private lemma supergoldenRatio_gt_293_div_200 : (293 : ℝ) / 200 < Real.supergoldenRatio :=
  Real.lt_supergoldenRatio_iff.mpr (by norm_num)

private lemma one_quarter_lt_log_supergoldenRatio :
    (1 : ℝ) / 4 < Real.log Real.supergoldenRatio := by
  have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200 / 293)
  have hinv : Real.log ((200 : ℝ) / 293) = -Real.log ((293 : ℝ) / 200) := by
    rw [show ((200 : ℝ) / 293) = ((293 : ℝ) / 200)⁻¹ by norm_num, Real.log_inv]
  have hlt : Real.log ((293 : ℝ) / 200) < Real.log Real.supergoldenRatio :=
    Real.log_lt_log (by norm_num) supergoldenRatio_gt_293_div_200
  linarith

private lemma log_75_div_2_lt :
    Real.log ((75 : ℝ) / 2) < (19 / 2 : ℝ) * Real.log Real.supergoldenRatio := by
  have hpow : ((75 : ℝ) / 2) ^ 2 < Real.supergoldenRatio ^ 19 :=
    calc
      ((75 : ℝ) / 2) ^ 2 < ((293 : ℝ) / 200) ^ 19 := by norm_num
      _ < Real.supergoldenRatio ^ 19 :=
        pow_lt_pow_left₀ supergoldenRatio_gt_293_div_200 (by norm_num) (by decide)
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

private lemma log_67_div_2_lt :
    Real.log ((67 : ℝ) / 2) < (28 / 3 : ℝ) * Real.log Real.supergoldenRatio := by
  have hpow : ((67 : ℝ) / 2) ^ 3 < Real.supergoldenRatio ^ 28 :=
    calc
      ((67 : ℝ) / 2) ^ 3 < ((293 : ℝ) / 200) ^ 28 := by norm_num
      _ < Real.supergoldenRatio ^ 28 :=
        pow_lt_pow_left₀ supergoldenRatio_gt_293_div_200 (by norm_num) (by decide)
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

private lemma ten_mul_add_46_le_three_pow {L : ℕ} (hL : 5 ≤ L) :
    10 * L + 46 ≤ 3 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma thirty_mul_sq_lt_three_pow {k : ℕ} (hk : 7 ≤ k) :
    30 * k ^ 2 < 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have hsq : (j + 1) ^ 2 ≤ 3 * j ^ 2 := by nlinarith
    calc
      30 * (j + 1) ^ 2 ≤ 30 * (3 * j ^ 2) := Nat.mul_le_mul_left 30 hsq
      _ = 3 * (30 * j ^ 2) := by ring
      _ < 3 * 3 ^ j := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 3 ^ (j + 1) := by rw [pow_succ]; ring

private lemma three_pow_le_add_eight_of_narayana_eq_factorial {n m k : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (h : narayana n = m.factorial)
    (hk : 8 * k + 2 * Nat.log 3 m + 14 ≤ m) :
    ((3 : ℝ) ^ k) ≤ (n : ℝ) + 8 := by
  have hfl := floor_factorial_bound_le_log_div_log_three hn hm h
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    floor_log_div_log_eq_natLog hm (by decide : 1 < 3), Int.cast_natCast] at hfl
  have hk_real :
      (k : ℝ) ≤ (m : ℝ) / 8 - (Nat.log 3 m : ℝ) / 4 - 7 / 4 := by
    have hk_cast : ((8 * k + 2 * Nat.log 3 m + 14 : ℕ) : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr hk
    push_cast at hk_cast
    linarith
  have hk_int : (k : ℤ) ≤ ⌊(m : ℝ) / 8 - (Nat.log 3 m : ℝ) / 4 - 7 / 4⌋ :=
    Int.le_floor.mpr hk_real
  have hk_le_log : (k : ℝ) ≤ Real.log ((n : ℝ) + 8) / Real.log 3 :=
    (by exact_mod_cast hk_int : (k : ℝ) ≤ _).trans hfl
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_pow : Real.log ((3 : ℝ) ^ k) ≤ Real.log ((n : ℝ) + 8) := by
    rw [Real.log_pow]
    exact (le_div_iff₀ hlog3).mp hk_le_log
  exact (Real.log_le_log_iff (pow_pos (by norm_num) k) (by positivity)).mp hlog_pow

private lemma natLog_three_le_of_lt_pow {m r : ℕ} (hm : m < 3 ^ (r + 1)) :
    Nat.log 3 m ≤ r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · by_contra! hgt
    have hpow : 3 ^ (r + 1) ≤ 3 ^ Nat.log 3 m := Nat.pow_le_pow_right (by decide) hgt
    have hle := hpow.trans (Nat.pow_log_le_self 3 hm_pos.ne')
    omega

/-- Any positive integer solution $(n, m)$ to $a_n = m!$ with $m \ge 6$ satisfies $m \le 68$ and
$n \le 630$. -/
theorem narayana_eq_factorial_upper_bounds {n m : ℕ} (hn : 1 ≤ n) (hm : 6 ≤ m)
    (h : narayana n = m.factorial) :
    m ≤ 68 ∧ n ≤ 630 := by
  have hn_lt := lt_three_add_mul_log_div_log_supergoldenRatio hn hm h
  have hlogα : 0 < Real.log Real.supergoldenRatio := Real.log_pos Real.one_lt_supergoldenRatio
  have hm_le_67 : m ≤ 67 := by
    by_contra! hm68
    rcases le_or_gt m 75 with hm75 | hm76
    · have hL3 : Nat.log 3 m ≤ 3 := natLog_three_le_of_lt_pow (by omega)
      have h3pow := three_pow_le_add_eight_of_narayana_eq_factorial hn (by omega) h
        (k := 6) (by omega)
      have hlog_m :
          Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio < 19 / 2 := by
        rw [div_lt_iff₀ hlogα]
        have hm_le_75 : (m : ℝ) / 2 ≤ 75 / 2 := by
          have : (m : ℝ) ≤ 75 := by exact_mod_cast hm75
          linarith
        exact (Real.log_le_log (by positivity) hm_le_75).trans_lt log_75_div_2_lt
      have hm_real : (m : ℝ) ≤ 75 := by exact_mod_cast hm75
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio :=
        div_nonneg (Real.log_nonneg (by
          have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith)) hlogα.le
      have hrhs :
          11 + (m : ℝ) * Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio < 729 := by
        rw [mul_div_assoc]
        nlinarith
      norm_num at h3pow
      linarith
    · let k : ℕ := (m - 6) / 10
      have hk7 : 7 ≤ k := by omega
      have hk_cond : 8 * k + 2 * Nat.log 3 m + 14 ≤ m := by
        rcases lt_or_ge m 81 with hm80 | hm81
        · have hL3 : Nat.log 3 m ≤ 3 := natLog_three_le_of_lt_pow (by omega)
          dsimp [k]; omega
        · rcases lt_or_ge m 86 with hm85 | hm86
          · have hL4 : Nat.log 3 m ≤ 4 := natLog_three_le_of_lt_pow (by omega)
            dsimp [k]; omega
          · have h10L : 10 * Nat.log 3 m + 46 ≤ m := by
              rcases le_or_gt (Nat.log 3 m) 4 with hL4 | hL5
              · omega
              · exact (ten_mul_add_46_le_three_pow hL5).trans
                  (Nat.pow_log_le_self 3 (by omega))
            dsimp [k]; omega
      have h3pow := three_pow_le_add_eight_of_narayana_eq_factorial hn (by omega) h hk_cond
      have hlog_split :
          Real.log ((m : ℝ) / 2) <
            (19 / 2 : ℝ) * Real.log Real.supergoldenRatio + ((m : ℝ) / 75 - 1) := by
        have heq : ((m : ℝ) / 2) = ((75 : ℝ) / 2) * ((m : ℝ) / 75) := by ring
        rw [heq, Real.log_mul (by norm_num) (by positivity)]
        linarith [log_75_div_2_lt,
          Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 75)]
      have hm75_nonneg : 0 ≤ (m : ℝ) / 75 - 1 := by
        have : (76 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm76
        linarith
      have hinv_lt :
          ((m : ℝ) / 75 - 1) / Real.log Real.supergoldenRatio ≤ 4 * ((m : ℝ) / 75 - 1) := by
        rw [div_le_iff₀ hlogα]
        nlinarith [one_quarter_lt_log_supergoldenRatio]
      have hquot_lt :
          Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio < 10 + (m : ℝ) / 15 := by
        have hdiv :
            Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio <
              19 / 2 + ((m : ℝ) / 75 - 1) / Real.log Real.supergoldenRatio := by
          rw [div_lt_iff₀ hlogα]
          have heq :
              (19 / 2 + ((m : ℝ) / 75 - 1) / Real.log Real.supergoldenRatio) *
                  Real.log Real.supergoldenRatio =
                (19 / 2 : ℝ) * Real.log Real.supergoldenRatio + ((m : ℝ) / 75 - 1) := by
            field_simp [hlogα.ne']
          linarith
        linarith
      have hm_le_k : (m : ℝ) ≤ 10 * (k : ℝ) + 15 := by
        have hnat : m ≤ 10 * k + 15 := by omega
        exact_mod_cast hnat
      have hk7_real : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hrhs_quad :
          11 + (m : ℝ) * Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio <
            30 * (k : ℝ) ^ 2 := by
        have hmul :
            (m : ℝ) * (Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio) <
              (m : ℝ) * (10 + (m : ℝ) / 15) :=
          mul_lt_mul_of_pos_left hquot_lt hm_pos
        rw [mul_div_assoc]
        nlinarith
      have h3pow_gt : 30 * (k : ℝ) ^ 2 < (3 : ℝ) ^ k := by
        exact_mod_cast thirty_mul_sq_lt_three_pow hk7
      linarith
  have hn_le_630 : n ≤ 630 := by
    have hm_le_real : (m : ℝ) ≤ 67 := by exact_mod_cast hm_le_67
    have hlog_le : Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio < 28 / 3 := by
      rw [div_lt_iff₀ hlogα]
      have hm2 : (m : ℝ) / 2 ≤ 67 / 2 := by linarith
      exact (Real.log_le_log (by positivity) hm2).trans_lt log_67_div_2_lt
    have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio :=
      div_nonneg (Real.log_nonneg (by
        have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith)) hlogα.le
    have hn_real_lt : (n : ℝ) < 629 := by
      rw [mul_div_assoc] at hn_lt
      nlinarith
    have hn_nat_lt : n < 629 := by exact_mod_cast hn_real_lt
    omega
  exact ⟨by omega, hn_le_630⟩

/-! ### 3. Complete resolution of the factorial Diophantine equation -/

private def narayanaStepLocal : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a, b, c) => (b, c, c + a)

private def narayanaFastLocal (n : ℕ) : ℕ :=
  (narayanaStepLocal^[n] (0, 1, 1)).1

private lemma narayanaStepLocal_iterate :
    ∀ n : ℕ, narayanaStepLocal^[n] (0, 1, 1) =
      (narayana n, narayana (n + 1), narayana (n + 2))
  | 0 => by
    simp [narayana_zero, narayana_one, narayana_two]
  | n + 1 => by
    rw [Function.iterate_succ_apply', narayanaStepLocal_iterate n]
    simp [narayanaStepLocal, narayana_add_three]

private lemma narayana_eq_fastLocal (n : ℕ) : narayana n = narayanaFastLocal n := by
  simp [narayanaFastLocal, narayanaStepLocal_iterate]

private def mod120Step : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a, b, c) => (b, c, (c + a) % 120)

private def narayanaMod120 (n : ℕ) : ℕ :=
  (mod120Step^[n] (0, 1, 1)).1

private lemma mod120Step_iterate :
    ∀ n : ℕ, mod120Step^[n] (0, 1, 1) =
      (narayana n % 120, narayana (n + 1) % 120, narayana (n + 2) % 120)
  | 0 => by
    simp [narayana_zero, narayana_one, narayana_two]
  | n + 1 => by
    rw [Function.iterate_succ_apply', mod120Step_iterate n]
    simp [mod120Step, narayana_add_three, Nat.add_mod]

private lemma narayana_mod_120_eq (n : ℕ) : narayana n % 120 = narayanaMod120 n := by
  simp [narayanaMod120, mod120Step_iterate]

private lemma narayanaMod120_ne_zero_of_lt_104 :
    ∀ k : Fin 104, narayanaMod120 (k.1 + 1) ≠ 0 := by
  decide

private lemma small_narayana_eq_factorial_mem :
    ∀ k : Fin 14, ∀ j : Fin 5,
      narayanaFastLocal (k.1 + 1) = (j.1 + 1).factorial →
        (k.1 + 1, j.1 + 1) ∈ ({(1, 1), (2, 1), (3, 1), (4, 2), (7, 3)} : Finset (ℕ × ℕ)) := by
  decide

private lemma padicValNat_three_factorial_18 : padicValNat 3 (Nat.factorial 18) = 8 := by
  rw [Nat.padicValNat_def]
  have hleg := Nat.Prime.sub_one_mul_multiplicity_factorial (p := 3) Nat.prime_three (n := 18)
  have hdig : (Nat.digits 3 18).sum = 2 := by decide
  omega

/-- The only positive integer solutions $(n, m)$ to the Diophantine equation $a_n = m!$ are
$(1, 1)$, $(2, 1)$, $(3, 1)$, $(4, 2)$, and $(7, 3)$. -/
theorem narayana_eq_factorial_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    narayana n = m.factorial ↔
      (n, m) ∈ ({(1, 1), (2, 1), (3, 1), (4, 2), (7, 3)} : Finset (ℕ × ℕ)) := by
  constructor
  · intro h
    rcases le_or_gt m 5 with hm5 | hm6
    · have hfac_le : m.factorial ≤ 120 :=
        (Nat.factorial_le hm5).trans (by decide : Nat.factorial 5 ≤ 120)
      have hn14 : n ≤ 14 := by
        by_contra! hn15
        have h15 : 15 ≤ n := hn15
        have ha15 : narayana 15 = 129 := by rw [narayana_eq_fastLocal]; decide
        have hmono := narayana_mono h15
        rw [ha15, h] at hmono
        omega
      have hk := small_narayana_eq_factorial_mem ⟨n - 1, by omega⟩ ⟨m - 1, by omega⟩
      simp only [Nat.sub_add_cancel hn, Nat.sub_add_cancel hm, ← narayana_eq_fastLocal] at hk
      exact hk h
    · have hbounds := narayana_eq_factorial_upper_bounds hn hm6 h
      rcases le_or_gt 18 m with hm18 | hm17
      · have hdvd18 : Nat.factorial 18 ∣ m.factorial := Nat.factorial_dvd_factorial hm18
        have hv8 : 8 ≤ padicValNat 3 (narayana n) := by
          rw [h, ← padicValNat_three_factorial_18]
          exact padicValNat_three_le_of_dvd (Nat.factorial_ne_zero m) hdvd18
        obtain ⟨δ, hδ, hshift⟩ := exists_delta_padicValNat_three_narayana_le hn
        have hv6 : 6 ≤ padicValNat 3 (n + δ) := by omega
        have hpos : 0 < n + δ := Nat.add_pos_left hn δ
        have h729 : 729 ≤ n + δ :=
          calc
            729 = 3 ^ 6 := by decide
            _ ≤ 3 ^ padicValNat 3 (n + δ) := Nat.pow_le_pow_right (by decide) hv6
            _ ≤ n + δ := Nat.le_of_dvd hpos (three_pow_padicValNat_dvd hpos.ne')
        have hδ8 : δ ≤ 8 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
          omega
        omega
      · have hn_lt := lt_three_add_mul_log_div_log_supergoldenRatio hn hm6 h
        have hlogα : 0 < Real.log Real.supergoldenRatio := Real.log_pos Real.one_lt_supergoldenRatio
        have hpow17 : ((17 : ℝ) / 2) ^ 2 < Real.supergoldenRatio ^ 12 :=
          calc
            ((17 : ℝ) / 2) ^ 2 < ((293 : ℝ) / 200) ^ 12 := by norm_num
            _ < Real.supergoldenRatio ^ 12 :=
              pow_lt_pow_left₀ supergoldenRatio_gt_293_div_200 (by norm_num) (by decide)
        have hlog17 : Real.log ((17 : ℝ) / 2) < 6 * Real.log Real.supergoldenRatio := by
          have hl := Real.log_lt_log (by norm_num) hpow17
          rw [Real.log_pow, Real.log_pow] at hl
          linarith
        have hquot6 : Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio < 6 := by
          rw [div_lt_iff₀ hlogα]
          have hm17_real : (m : ℝ) / 2 ≤ 17 / 2 := by
            have : (m : ℝ) ≤ 17 := by exact_mod_cast Nat.le_of_lt_succ hm17
            linarith
          exact (Real.log_le_log (by positivity) hm17_real).trans_lt hlog17
        have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) / 2) / Real.log Real.supergoldenRatio :=
          div_nonneg (Real.log_nonneg (by
            have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
            linarith)) hlogα.le
        have hm17_cast : (m : ℝ) ≤ 17 := by exact_mod_cast Nat.le_of_lt_succ hm17
        have hn105 : (n : ℝ) < 105 := by
          rw [mul_div_assoc] at hn_lt
          nlinarith
        have hn104 : n ≤ 104 := by
          have : n < 105 := by exact_mod_cast hn105
          omega
        have hdvd120 : 120 ∣ narayana n := by
          rw [h, show (120 : ℕ) = Nat.factorial 5 by decide]
          exact Nat.factorial_dvd_factorial (by omega)
        have hmod0 : narayanaMod120 n = 0 := by
          rw [← narayana_mod_120_eq]
          exact Nat.mod_eq_zero_of_dvd hdvd120
        have hnz := narayanaMod120_ne_zero_of_lt_104 ⟨n - 1, by omega⟩
        rw [Nat.sub_add_cancel hn] at hnz
        exact absurd hmod0 hnz
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [narayana_one]; decide
    · rw [narayana_two]; decide
    · rw [narayana_three]; decide
    · rw [narayana_four]; decide
    · rw [narayana_seven]; decide

end Papers.arxiv_2112_06187
