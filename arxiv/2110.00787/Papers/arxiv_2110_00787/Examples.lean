module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Lei Shang, Min Wu, "On upper and
   lower fast Knintchine spectra of continued fractions", arXiv:2110.00787,
   https://arxiv.org/abs/2110.00787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00787.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth-Rate Inequalities and Examples for Fast Khintchine Spectra

This module formalizes under standard Lean axioms the general ordering between exponential and
consecutive-ratio growth rates together with the polynomial and separation examples:

1. **General inequality ($B \le \beta$)**:
   `upperGrowthRate_le_seqRatioGrowthRate`.
2. **Polynomial growth ($\psi(n) = n^p$)**:
   `polyGrowth_pos`, `polyGrowth_mono`, `polyGrowth_div_nat_tendsto`, `lowerGrowthRate_rpow`,
   `upperGrowthRate_rpow`, and `seqRatioGrowthRate_rpow`, showing $b = B = \beta = 1$.
3. **Strict separation example**:
   `factPartialSum`, `evenFactSum`, `oddFactSum`, and `separationSeq`, a positive non-decreasing
   sequence with $\psi(n) / n \to \infty$ satisfying $b = 3$, $B = 4$, and $\beta = 15$.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_00787

/-! ### General growth-rate inequalities -/

section GrowthRateInequalities

private lemma tendsto_ereal_coe {u : ℕ → ℝ} {c : ℝ} (h : Tendsto u atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop (𝓝 ((c : ℝ) : EReal)) :=
  EReal.tendsto_coe.mpr h

private lemma le_liminf_ereal_of_eventually_le {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, c ≤ u n) :
    ((c : ℝ) : EReal) ≤ liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h] with n hn
  exact EReal.coe_le_coe_iff.mpr hn

private lemma liminf_ereal_le_of_subseq_tendsto {u : ℕ → ℝ} {φ : ℕ → ℕ} {c : ℝ}
    (hφ : Tendsto φ atTop atTop) (hu : Tendsto (fun k : ℕ ↦ u (φ k)) atTop (𝓝 c)) :
    liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop ≤ ((c : ℝ) : EReal) := by
  have hcomp :
      liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop ≤
        liminf (fun k : ℕ ↦ ((u (φ k) : ℝ) : EReal)) atTop :=
    hφ.liminf_le_liminf_comp (u := fun n : ℕ ↦ ((u n : ℝ) : EReal))
  exact hcomp.trans_eq (tendsto_ereal_coe hu).liminf_eq

private lemma le_limsup_ereal_of_subseq_tendsto {u : ℕ → ℝ} {φ : ℕ → ℕ} {c : ℝ}
    (hφ : Tendsto φ atTop atTop) (hu : Tendsto (fun k : ℕ ↦ u (φ k)) atTop (𝓝 c)) :
    ((c : ℝ) : EReal) ≤ limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop := by
  have hcomp :
      limsup (fun k : ℕ ↦ ((u (φ k) : ℝ) : EReal)) atTop ≤
        limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop :=
    hφ.limsup_comp_le_limsup (u := fun n : ℕ ↦ ((u n : ℝ) : EReal))
  exact (tendsto_ereal_coe hu).limsup_eq.symm.trans_le hcomp

private lemma limsup_ereal_le_of_eventually_le_tendsto {u v : ℕ → ℝ} {c : ℝ}
    (huv : ∀ᶠ n : ℕ in atTop, u n ≤ v n) (hv : Tendsto v atTop (𝓝 c)) :
    limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop ≤ ((c : ℝ) : EReal) := by
  have hle :
      limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop ≤
        limsup (fun n : ℕ ↦ ((v n : ℝ) : EReal)) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [huv] with n hn
    exact EReal.coe_le_coe_iff.mpr hn
  exact hle.trans_eq (tendsto_ereal_coe hv).limsup_eq

/-- For a positive sequence `ψ` on `ℕ \ {0}`, the upper exponential growth rate `B` does not
exceed the consecutive-ratio upper growth rate `β`. -/
theorem upperGrowthRate_le_seqRatioGrowthRate {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) :
    upperGrowthRate ψ ≤ seqRatioGrowthRate ψ := by
  by_contra! hlt
  obtain ⟨r, hr_seq, hr_upp⟩ := exists_between hlt
  have hr_pos : 0 < r := lt_of_le_of_lt bot_le hr_seq
  have hr_lt_top : r < ⊤ := lt_of_lt_of_le hr_upp le_top
  set M : ℝ := r.toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hr_pos.ne' hr_lt_top.ne
  have hr_eq : ENNReal.ofReal M = r := ENNReal.ofReal_toReal hr_lt_top.ne
  rw [seqRatioGrowthRate_def, ← hr_eq] at hr_seq
  have hev_lt : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (ψ (n + 1) / ψ n) < ENNReal.ofReal M :=
    eventually_lt_of_limsup_lt hr_seq
  rw [eventually_atTop] at hev_lt
  obtain ⟨N₀, hN₀⟩ := hev_lt
  set N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hstep : ∀ n : ℕ, N ≤ n → ψ (n + 1) ≤ M * ψ n := by
    intro n hn
    have hlt_ofReal := hN₀ n (le_trans (le_max_left N₀ 1) hn)
    have hdiv_lt : ψ (n + 1) / ψ n < M := (ENNReal.ofReal_lt_ofReal_iff hM_pos).mp hlt_ofReal
    have hψn_pos : 0 < ψ n := hpos n (le_trans hN1 hn)
    exact (div_lt_iff₀ hψn_pos).mp hdiv_lt |>.le
  have hiter : ∀ k : ℕ, ψ (N + k) ≤ M ^ k * ψ N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ψ (N + (k + 1)) = ψ ((N + k) + 1) := by ring_nf
        _ ≤ M * ψ (N + k) := hstep (N + k) (Nat.le_add_right N k)
        _ ≤ M * (M ^ k * ψ N) := mul_le_mul_of_nonneg_left ih hM_pos.le
        _ = M ^ (k + 1) * ψ N := by ring
  set C : ℝ := ψ N / M ^ N
  have hC_pos : 0 < C := div_pos (hpos N hN1) (pow_pos hM_pos N)
  have hlog_bound : ∀ᶠ n : ℕ in atTop, Real.log (ψ n) / n ≤ Real.log C / n + Real.log M := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans hN1 hn)
    have hψn_pos : 0 < ψ n := hpos n (le_trans hN1 hn)
    have hbound : ψ n ≤ C * M ^ n := by
      have hk := hiter (n - N)
      rw [Nat.add_sub_cancel' hn] at hk
      have hpow : M ^ (n - N) * ψ N = C * M ^ n := by
        have hMN : M ^ N ≠ 0 := pow_ne_zero N hM_pos.ne'
        calc
          M ^ (n - N) * ψ N = (ψ N / M ^ N) * (M ^ (n - N) * M ^ N) := by
            field_simp [hMN]
          _ = C * M ^ (n - N + N) := by rw [← pow_add]
          _ = C * M ^ n := by rw [Nat.sub_add_cancel hn]
      exact hk.trans_eq hpow
    have hCM_pos : 0 < C * M ^ n := mul_pos hC_pos (pow_pos hM_pos n)
    have hlog_le : Real.log (ψ n) ≤ Real.log C + n * Real.log M := by
      calc
        Real.log (ψ n) ≤ Real.log (C * M ^ n) := Real.log_le_log hψn_pos hbound
        _ = Real.log C + Real.log (M ^ n) := Real.log_mul hC_pos.ne' (pow_ne_zero n hM_pos.ne')
        _ = Real.log C + n * Real.log M := by rw [Real.log_pow]
    calc
      Real.log (ψ n) / n ≤ (Real.log C + n * Real.log M) / n :=
        div_le_div_of_nonneg_right hlog_le hn_pos.le
      _ = Real.log C / n + Real.log M := by
        field_simp [hn_pos.ne']
  have htend :
      Tendsto (fun n : ℕ ↦ Real.log C / n + Real.log M) atTop (𝓝 (Real.log M)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ Real.log C / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using hdiv.add tendsto_const_nhds
  have hlimsup_le :
      limsup (fun n : ℕ ↦ ((Real.log (ψ n) / n : ℝ) : EReal)) atTop ≤
        ((Real.log M : ℝ) : EReal) :=
    limsup_ereal_le_of_eventually_le_tendsto hlog_bound htend
  have hupp_le : upperGrowthRate ψ ≤ r := by
    rw [upperGrowthRate_def]
    calc
      EReal.exp (limsup (fun n : ℕ ↦ ((Real.log (ψ n) / n : ℝ) : EReal)) atTop) ≤
          EReal.exp ((Real.log M : ℝ) : EReal) :=
        EReal.exp_monotone hlimsup_le
      _ = ENNReal.ofReal (Real.exp (Real.log M)) := EReal.exp_coe _
      _ = r := by rw [Real.exp_log hM_pos, hr_eq]
  exact not_lt_of_ge hupp_le hr_upp

end GrowthRateInequalities

/-! ### Polynomial growth example -/

section PolynomialExample

/-- For every real exponent `p` and `n ≥ 1`, `(n : ℝ) ^ p` is strictly positive. -/
theorem polyGrowth_pos {p : ℝ} (n : ℕ) (hn : 1 ≤ n) : 0 < (n : ℝ) ^ p :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) p

/-- For `p ≥ 0`, the polynomial sequence `n ↦ (n : ℝ) ^ p` is non-decreasing on `n ≥ 1`. -/
theorem polyGrowth_mono {p : ℝ} (hp : 0 ≤ p) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (m : ℝ) ^ p ≤ (n : ℝ) ^ p :=
  Real.rpow_le_rpow (Nat.cast_pos.mpr hm).le (Nat.cast_le.mpr hmn) hp

/-- For `p > 1`, `(n : ℝ) ^ p / n → ∞` as `n → ∞`. -/
theorem polyGrowth_div_nat_tendsto {p : ℝ} (hp : 1 < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p / n) atTop atTop := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_sub hn_pos, Real.rpow_one]

private lemma tendsto_log_rpow_div_nat {p : ℝ} :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) ^ p) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ p * (Real.log (n : ℝ) / n)) atTop (𝓝 (p * 0)) :=
    tendsto_const_nhds.mul hlog
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.log_rpow hn_pos, mul_div_assoc]

/-- The polynomial function `n ↦ (n : ℝ) ^ p` has lower exponential growth rate `b = 1`. -/
theorem lowerGrowthRate_rpow {p : ℝ} :
    lowerGrowthRate (fun n : ℕ ↦ (n : ℝ) ^ p) = 1 := by
  rw [lowerGrowthRate_def, (tendsto_ereal_coe tendsto_log_rpow_div_nat).liminf_eq]
  simp

/-- The polynomial function `n ↦ (n : ℝ) ^ p` has upper exponential growth rate `B = 1`. -/
theorem upperGrowthRate_rpow {p : ℝ} :
    upperGrowthRate (fun n : ℕ ↦ (n : ℝ) ^ p) = 1 := by
  rw [upperGrowthRate_def, (tendsto_ereal_coe tendsto_log_rpow_div_nat).limsup_eq]
  simp

/-- The polynomial function `n ↦ (n : ℝ) ^ p` has consecutive-ratio growth rate `β = 1`. -/
theorem seqRatioGrowthRate_rpow {p : ℝ} :
    seqRatioGrowthRate (fun n : ℕ ↦ (n : ℝ) ^ p) = 1 := by
  have hbase : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    push_cast
    field_simp [hn_ne]
  have hrpow : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) / n) ^ p) atTop (𝓝 ((1 : ℝ) ^ p)) :=
    (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hbase
  rw [Real.one_rpow] at hrpow
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p / (n : ℝ) ^ p) atTop (𝓝 1) := by
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have henn :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ p / (n : ℝ) ^ p))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
    (ENNReal.continuous_ofReal.tendsto 1).comp hratio
  rw [ENNReal.ofReal_one] at henn
  rw [seqRatioGrowthRate_def, henn.limsup_eq]

end PolynomialExample

/-! ### Concrete separation example (`b = 3`, `B = 4`, `β = 15`) -/

section SeparationExample

/-- Partial sum of factorials $n_k = \sum_{j=1}^k j!$, with $n_0 = 0$. -/
def factPartialSum (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, Nat.factorial j

/-- Definitional unfolding of `factPartialSum`. -/
theorem factPartialSum_def (k : ℕ) :
    factPartialSum k = ∑ j ∈ Finset.Icc 1 k, Nat.factorial j := by rfl

/-- Partial sum of even factorials $\sum_{j=1}^k (2j)!$. -/
def evenFactSum (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, Nat.factorial (2 * j)

/-- Definitional unfolding of `evenFactSum`. -/
theorem evenFactSum_def (k : ℕ) :
    evenFactSum k = ∑ j ∈ Finset.Icc 1 k, Nat.factorial (2 * j) := by rfl

/-- Partial sum of odd factorials $\sum_{j=1}^k (2j - 1)!$. -/
def oddFactSum (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 k, Nat.factorial (2 * j - 1)

/-- Definitional unfolding of `oddFactSum`. -/
theorem oddFactSum_def (k : ℕ) :
    oddFactSum k = ∑ j ∈ Finset.Icc 1 k, Nat.factorial (2 * j - 1) := by rfl

private lemma factPartialSum_zero : factPartialSum 0 = 0 := by
  simp [factPartialSum_def]

private lemma factPartialSum_succ (k : ℕ) :
    factPartialSum (k + 1) = factPartialSum k + Nat.factorial (k + 1) := by
  rw [factPartialSum_def, Finset.sum_Icc_succ_top (by omega), ← factPartialSum_def]

private lemma evenFactSum_zero : evenFactSum 0 = 0 := by
  simp [evenFactSum_def]

private lemma evenFactSum_succ (k : ℕ) :
    evenFactSum (k + 1) = evenFactSum k + Nat.factorial (2 * (k + 1)) := by
  rw [evenFactSum_def, Finset.sum_Icc_succ_top (by omega), ← evenFactSum_def]

private lemma oddFactSum_zero : oddFactSum 0 = 0 := by
  simp [oddFactSum_def]

private lemma oddFactSum_succ (k : ℕ) :
    oddFactSum (k + 1) = oddFactSum k + Nat.factorial (2 * k + 1) := by
  rw [oddFactSum_def, Finset.sum_Icc_succ_top (by omega), ← oddFactSum_def]
  have hidx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hidx]

private lemma factPartialSum_strictMono : StrictMono factPartialSum := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [factPartialSum_succ]
  have hpos : 0 < Nat.factorial (k + 1) := Nat.factorial_pos (k + 1)
  omega

/-- Every natural number `k` satisfies `k ≤ factPartialSum k`. -/
theorem le_factPartialSum (k : ℕ) : k ≤ factPartialSum k := by
  induction k with
  | zero => simp [factPartialSum_def]
  | succ k ih =>
    rw [factPartialSum_succ]
    have hpos : 1 ≤ Nat.factorial (k + 1) := Nat.factorial_pos (k + 1)
    omega

private lemma factPartialSum_two_mul (k : ℕ) :
    factPartialSum (2 * k) = oddFactSum k + evenFactSum k := by
  induction k with
  | zero => simp [factPartialSum_zero, oddFactSum_zero, evenFactSum_zero]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, factPartialSum_succ, factPartialSum_succ, ih, oddFactSum_succ, evenFactSum_succ]
    have h2 : (2 * k + 1) + 1 = 2 * (k + 1) := by omega
    rw [h2]
    ring

private lemma factPartialSum_two_mul_add_one (k : ℕ) :
    factPartialSum (2 * k + 1) = oddFactSum (k + 1) + evenFactSum k := by
  rw [factPartialSum_succ, factPartialSum_two_mul, oddFactSum_succ]
  ring

private lemma factorial_le_factPartialSum {m : ℕ} (hm : 1 ≤ m) :
    Nat.factorial m ≤ factPartialSum m := by
  rw [factPartialSum_def]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)

private lemma factPartialSum_le_two_mul_factorial {m : ℕ} (hm : 1 ≤ m) :
    factPartialSum m ≤ 2 * Nat.factorial m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [factPartialSum_succ, factPartialSum_zero]
    norm_num
  | succ m hm ih =>
    rw [factPartialSum_succ, Nat.factorial_succ]
    have hle : 2 * Nat.factorial m ≤ (m + 1) * Nat.factorial m :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private lemma self_le_factorial (k : ℕ) : k ≤ Nat.factorial k := by
  induction k with
  | zero => simp
  | succ k _ =>
    rw [Nat.factorial_succ]
    exact Nat.le_mul_of_pos_right (k + 1) (Nat.factorial_pos k)

private lemma sq_le_factorial_succ (k : ℕ) : k ^ 2 ≤ Nat.factorial (k + 1) := by
  rw [Nat.factorial_succ, sq]
  exact Nat.mul_le_mul (by omega) (self_le_factorial k)

/-- Piecewise sequence exhibiting $b = 3$, $B = 4$, and $\beta = 15$, taking value `1` at `0`
and following the alternating exponential blocks on $(n_{2k-1}, n_{2k}]$ and
$(n_{2k}, n_{2k+1}]$. -/
noncomputable def separationSeq (n : ℕ) : ℝ :=
  if n = 0 then 1
  else
    let m := Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m)
    if m % 2 = 0 then
      (5 : ℝ) ^ (m / 2 - 1) * (4 : ℝ) ^ (n - oddFactSum (m / 2)) *
        (3 : ℝ) ^ oddFactSum (m / 2)
    else
      (5 : ℝ) ^ (m / 2) * (4 : ℝ) ^ evenFactSum (m / 2) *
        (3 : ℝ) ^ (n - evenFactSum (m / 2))

/-- Definitional unfolding of `separationSeq`. -/
theorem separationSeq_def (n : ℕ) :
    separationSeq n =
      if n = 0 then 1
      else
        let m := Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m)
        if m % 2 = 0 then
          (5 : ℝ) ^ (m / 2 - 1) * (4 : ℝ) ^ (n - oddFactSum (m / 2)) *
            (3 : ℝ) ^ oddFactSum (m / 2)
        else
          (5 : ℝ) ^ (m / 2) * (4 : ℝ) ^ evenFactSum (m / 2) *
            (3 : ℝ) ^ (n - evenFactSum (m / 2)) := by rfl

private lemma find_factPartialSum_eq {m n : ℕ} (hm : 1 ≤ m)
    (hlo : factPartialSum (m - 1) < n) (hhi : n ≤ factPartialSum m) :
    Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m) = m := by
  refine (Nat.find_eq_iff (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m)).mpr
    ⟨hhi, fun j hj hle ↦ ?_⟩
  have hj' : j ≤ m - 1 := by omega
  have hmono : factPartialSum j ≤ factPartialSum (m - 1) :=
    factPartialSum_strictMono.monotone hj'
  omega

private lemma separationSeq_even_interval {k n : ℕ} (hk : 1 ≤ k)
    (hlo : factPartialSum (2 * k - 1) < n) (hhi : n ≤ factPartialSum (2 * k)) :
    separationSeq n =
      (5 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (n - oddFactSum k) * (3 : ℝ) ^ oddFactSum k := by
  have hn_pos : 1 ≤ n := by
    have h0 := Nat.zero_le (factPartialSum (2 * k - 1))
    omega
  have hm_eq :
      Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m) = 2 * k :=
    find_factPartialSum_eq (by omega) hlo hhi
  rw [separationSeq_def, ite_eq_right_iff.mpr (fun h0 ↦ by omega), hm_eq]
  simp

private lemma separationSeq_odd_interval {k n : ℕ}
    (hlo : factPartialSum (2 * k) < n) (hhi : n ≤ factPartialSum (2 * k + 1)) :
    separationSeq n =
      (5 : ℝ) ^ k * (4 : ℝ) ^ evenFactSum k * (3 : ℝ) ^ (n - evenFactSum k) := by
  have hn_pos : 1 ≤ n := by
    have h0 := Nat.zero_le (factPartialSum (2 * k))
    omega
  have hm_eq :
      Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m) = 2 * k + 1 :=
    find_factPartialSum_eq (by omega) (by simpa using hlo) hhi
  rw [separationSeq_def, ite_eq_right_iff.mpr (fun h0 ↦ by omega), hm_eq]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hdiv]

private lemma separationSeq_one : separationSeq 1 = 3 := by
  have h := separationSeq_odd_interval (k := 0) (n := 1)
    (by simp [factPartialSum_zero]) (by rw [factPartialSum_succ, factPartialSum_zero]; norm_num)
  simpa [evenFactSum_zero] using h

private lemma sepIndex_spec {n : ℕ} (hn : 1 ≤ n) :
    let m := Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m)
    1 ≤ m ∧ factPartialSum (m - 1) < n ∧ n ≤ factPartialSum m := by
  set hex : ∃ m : ℕ, n ≤ factPartialSum m := ⟨n, le_factPartialSum n⟩
  set m := Nat.find hex
  have hhi : n ≤ factPartialSum m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, factPartialSum_zero] at hhi; omega
  have hlo : factPartialSum (m - 1) < n := by
    by_contra! hle
    exact absurd hle (Nat.find_min hex (by omega : m - 1 < m))
  exact ⟨by omega, hlo, hhi⟩

private lemma separationSeq_interval_cases {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧ factPartialSum (2 * k - 1) < n ∧ n ≤ factPartialSum (2 * k)) ∨
      (∃ k : ℕ, factPartialSum (2 * k) < n ∧ n ≤ factPartialSum (2 * k + 1)) := by
  obtain ⟨hm1, hlo, hhi⟩ := sepIndex_spec hn
  set m := Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m)
  by_cases hev : m % 2 = 0
  · refine Or.inl ⟨m / 2, by omega, ?_, ?_⟩
    · rwa [show 2 * (m / 2) - 1 = m - 1 by omega]
    · rwa [show 2 * (m / 2) = m by omega]
  · refine Or.inr ⟨m / 2, ?_, ?_⟩
    · rwa [show 2 * (m / 2) = m - 1 by omega]
    · rwa [show 2 * (m / 2) + 1 = m by omega]

private lemma oddFactSum_le_factPartialSum_odd {k : ℕ} (hk : 1 ≤ k) :
    oddFactSum k ≤ factPartialSum (2 * k - 1) := by
  have hidx : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [hidx, factPartialSum_two_mul_add_one, Nat.sub_add_cancel hk]
  omega

private lemma evenFactSum_le_factPartialSum_even (k : ℕ) :
    evenFactSum k ≤ factPartialSum (2 * k) := by
  rw [factPartialSum_two_mul]
  omega

private lemma separationSeq_even_endpoint {k : ℕ} (hk : 1 ≤ k) :
    separationSeq (factPartialSum (2 * k)) =
      (5 : ℝ) ^ (k - 1) * (4 : ℝ) ^ evenFactSum k * (3 : ℝ) ^ oddFactSum k := by
  have hlo : factPartialSum (2 * k - 1) < factPartialSum (2 * k) :=
    factPartialSum_strictMono (by omega)
  rw [separationSeq_even_interval hk hlo le_rfl, factPartialSum_two_mul,
    Nat.add_sub_cancel_left]

private lemma separationSeq_succ_even_endpoint {k : ℕ} (hk : 1 ≤ k) :
    separationSeq (factPartialSum (2 * k) + 1) = 15 * separationSeq (factPartialSum (2 * k)) := by
  have hhi : factPartialSum (2 * k) + 1 ≤ factPartialSum (2 * k + 1) := by
    rw [factPartialSum_succ]
    have hfac : 1 ≤ Nat.factorial (2 * k + 1) := Nat.factorial_pos _
    omega
  rw [separationSeq_odd_interval (Nat.lt_add_one _) hhi, separationSeq_even_endpoint hk,
    factPartialSum_two_mul, Nat.add_right_comm, Nat.add_sub_cancel]
  have h5k : (5 : ℝ) ^ k = 5 * (5 : ℝ) ^ (k - 1) := by
    calc
      (5 : ℝ) ^ k = (5 : ℝ) ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
      _ = 5 * (5 : ℝ) ^ (k - 1) := by rw [pow_succ]; ring
  rw [h5k, pow_succ]
  ring

private lemma separationSeq_succ_mul {n : ℕ} (hn : 1 ≤ n) :
    separationSeq (n + 1) = 3 * separationSeq n ∨
      separationSeq (n + 1) = 4 * separationSeq n ∨
      separationSeq (n + 1) = 15 * separationSeq n := by
  rcases separationSeq_interval_cases hn with ⟨k, hk, hlo, hhi⟩ | ⟨k, hlo, hhi⟩
  · rcases eq_or_lt_of_le hhi with rfl | hlt
    · exact Or.inr (Or.inr (separationSeq_succ_even_endpoint hk))
    · refine Or.inr (Or.inl ?_)
      rw [separationSeq_even_interval hk hlo hhi,
        separationSeq_even_interval hk (Nat.lt_succ_of_lt hlo) hlt]
      have hsub : oddFactSum k ≤ n := le_trans (oddFactSum_le_factPartialSum_odd hk) hlo.le
      rw [show n + 1 - oddFactSum k = (n - oddFactSum k) + 1 by omega, pow_succ]
      ring
  · rcases eq_or_lt_of_le hhi with rfl | hlt
    · refine Or.inr (Or.inl ?_)
      have hlo1 : factPartialSum (2 * (k + 1) - 1) < factPartialSum (2 * k + 1) + 1 := by
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        exact Nat.lt_add_one _
      have hhi1 : factPartialSum (2 * k + 1) + 1 ≤ factPartialSum (2 * (k + 1)) := by
        have hstep :
            factPartialSum (2 * (k + 1)) =
              factPartialSum (2 * k + 1) + Nat.factorial (2 * (k + 1)) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, factPartialSum_succ]
        have hfac : 1 ≤ Nat.factorial (2 * (k + 1)) := Nat.factorial_pos _
        omega
      rw [separationSeq_odd_interval hlo le_rfl,
        separationSeq_even_interval (by omega) hlo1 hhi1,
        factPartialSum_two_mul_add_one, Nat.add_sub_cancel, Nat.add_assoc,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel, pow_succ]
      ring
    · refine Or.inl ?_
      rw [separationSeq_odd_interval hlo hhi,
        separationSeq_odd_interval (Nat.lt_succ_of_lt hlo) hlt]
      have hsub : evenFactSum k ≤ n := le_trans (evenFactSum_le_factPartialSum_even k) hlo.le
      rw [show n + 1 - evenFactSum k = (n - evenFactSum k) + 1 by omega, pow_succ]
      ring

/-- For every `n ≥ 1`, `separationSeq n` is strictly positive. -/
theorem separationSeq_pos (n : ℕ) (hn : 1 ≤ n) : 0 < separationSeq n := by
  rcases separationSeq_interval_cases hn with ⟨k, hk, hlo, hhi⟩ | ⟨k, hlo, hhi⟩
  · rw [separationSeq_even_interval hk hlo hhi]; positivity
  · rw [separationSeq_odd_interval hlo hhi]; positivity

/-- `separationSeq` is non-decreasing on `n ≥ 1`. -/
theorem separationSeq_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    separationSeq m ≤ separationSeq n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hpos : 0 < separationSeq n := separationSeq_pos n (le_trans hm hmn)
    have hsucc : separationSeq n ≤ separationSeq (n + 1) := by
      rcases separationSeq_succ_mul (le_trans hm hmn) with h3 | h4 | h15 <;> linarith
    exact ih.trans hsucc

private lemma three_pow_le_separationSeq {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ n ≤ separationSeq n := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one, separationSeq_one]
  | succ n hn ih =>
    have hpos : 0 < separationSeq n := separationSeq_pos n hn
    have h3 : 3 * separationSeq n ≤ separationSeq (n + 1) := by
      rcases separationSeq_succ_mul hn with h3 | h4 | h15 <;> linarith
    calc
      (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by ring
      _ ≤ 3 * separationSeq n := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ separationSeq (n + 1) := h3

/-- The separation sequence grows superlinearly: `separationSeq n / n → ∞` as `n → ∞`. -/
theorem separationSeq_div_nat_tendsto :
    Tendsto (fun n : ℕ ↦ separationSeq n / n) atTop atTop := by
  have hsq : ∀ n : ℕ, 4 ≤ n → (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn_real : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hstep : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by push_cast; nlinarith
      calc
        ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := hstep
        _ ≤ 3 * (3 : ℝ) ^ n := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (3 : ℝ) ^ (n + 1) := by ring
  refine tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h3 : (n : ℝ) ^ 2 ≤ separationSeq n :=
    (hsq n hn).trans (three_pow_le_separationSeq (by omega))
  rw [le_div_iff₀ hn_pos, sq] at *
  exact h3

private lemma tendsto_factPartialSum_add (c : ℕ) :
    Tendsto (fun k : ℕ ↦ factPartialSum (2 * k + c)) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ le_factPartialSum (2 * k + c))
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)

private lemma tendsto_div_two_mul_add_one :
    Tendsto (fun k : ℕ ↦ (2 : ℝ) / (2 * (k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two))

private lemma tendsto_div_nat_cast :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_nat_div_factPartialSum {f : ℕ → ℕ}
    (hf : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ f k) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / (factPartialSum (f k) : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ tendsto_div_nat_cast
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsq : k ^ 2 ≤ factPartialSum (f k) := by
    calc
      k ^ 2 ≤ Nat.factorial (k + 1) := sq_le_factorial_succ k
      _ ≤ factPartialSum (k + 1) := factorial_le_factPartialSum (by omega)
      _ ≤ factPartialSum (f k) := factPartialSum_strictMono.monotone (hf k hk)
  have hsq_r : (k : ℝ) ^ 2 ≤ (factPartialSum (f k) : ℝ) := by exact_mod_cast hsq
  have hden_pos : (0 : ℝ) < factPartialSum (f k) := lt_of_lt_of_le (by positivity) hsq_r
  rw [div_le_div_iff₀ hden_pos hk_pos, one_mul, ← sq]
  exact hsq_r

private lemma tendsto_one_sub_div {a b c : ℕ → ℕ}
    (hc : ∀ k : ℕ, 1 ≤ k → 1 ≤ c k) (hsum : ∀ k : ℕ, c k = a k + b k)
    (ha : Tendsto (fun k : ℕ ↦ (a k : ℝ) / (c k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ (b k : ℝ) / (c k : ℝ)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (a k : ℝ) / (c k : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ha
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hc_ne : (c k : ℝ) ≠ 0 := by exact_mod_cast (by have := hc k hk; omega : c k ≠ 0)
  have hsum_r : (c k : ℝ) = (a k : ℝ) + (b k : ℝ) := by exact_mod_cast hsum k
  rw [one_sub_div hc_ne, hsum_r, add_sub_cancel_left]

private lemma ereal_exp_coe_log {x : ℝ} (hx : 0 < x) :
    EReal.exp ((Real.log x : ℝ) : EReal) = ENNReal.ofReal x := by
  rw [EReal.exp_coe, Real.exp_log hx]

/-- The separation sequence has lower exponential growth rate `b = 3`. -/
theorem lowerGrowthRate_separationSeq : lowerGrowthRate separationSeq = 3 := by
  have hlo : (3 : ℝ≥0∞) ≤ lowerGrowthRate separationSeq := by
    have hev : ∀ᶠ n : ℕ in atTop, Real.log 3 ≤ Real.log (separationSeq n) / n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog : (n : ℝ) * Real.log 3 ≤ Real.log (separationSeq n) :=
        (Real.log_pow 3 n).symm.trans_le
          (Real.log_le_log (by positivity) (three_pow_le_separationSeq hn))
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
    rw [lowerGrowthRate_def]
    calc
      (3 : ℝ≥0∞) = EReal.exp ((Real.log 3 : ℝ) : EReal) := by
        rw [ereal_exp_coe_log (by norm_num)]; norm_num
      _ ≤ EReal.exp (liminf (fun n : ℕ ↦ ((Real.log (separationSeq n) / n : ℝ) : EReal)) atTop) :=
        EReal.exp_monotone (le_liminf_ereal_of_eventually_le hev)
  have hhi : lowerGrowthRate separationSeq ≤ 3 := by
    let φ : ℕ → ℕ := fun k ↦ factPartialSum (2 * k + 1)
    have hk_div : Tendsto (fun k : ℕ ↦ (k : ℝ) / (φ k : ℝ)) atTop (𝓝 0) :=
      tendsto_nat_div_factPartialSum (fun k _ ↦ by omega)
    have heven_div : Tendsto (fun k : ℕ ↦ (evenFactSum k : ℝ) / (φ k : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        tendsto_div_two_mul_add_one
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hnum : (evenFactSum k : ℝ) ≤ 2 * (Nat.factorial (2 * k) : ℝ) := by
        exact_mod_cast (evenFactSum_le_factPartialSum_even k).trans
          (factPartialSum_le_two_mul_factorial (by omega))
      have hden : (2 * (k : ℝ) + 1) * (Nat.factorial (2 * k) : ℝ) ≤ (φ k : ℝ) := by
        exact_mod_cast (by
          rw [← Nat.factorial_succ]; exact factorial_le_factPartialSum (by omega) :
          (2 * k + 1) * Nat.factorial (2 * k) ≤ φ k)
      have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      have hfac_pos : (0 : ℝ) < Nat.factorial (2 * k) := by
        exact_mod_cast Nat.factorial_pos (2 * k)
      have hφ_pos : (0 : ℝ) < φ k := lt_of_lt_of_le (mul_pos hden_pos hfac_pos) hden
      rw [div_le_div_iff₀ hφ_pos hden_pos]
      nlinarith
    have hodd_div : Tendsto (fun k : ℕ ↦ (oddFactSum (k + 1) : ℝ) / (φ k : ℝ)) atTop (𝓝 1) :=
      tendsto_one_sub_div (fun k _ ↦ le_trans (by omega) (le_factPartialSum (2 * k + 1)))
        (fun k ↦ (factPartialSum_two_mul_add_one k).trans (add_comm _ _)) heven_div
    have hsubseq :
        Tendsto (fun k : ℕ ↦ Real.log (separationSeq (φ k)) / (φ k : ℝ)) atTop
          (𝓝 (Real.log 3)) := by
      have hcomb :
          Tendsto
            (fun k : ℕ ↦
              ((k : ℝ) / (φ k : ℝ)) * Real.log 5 +
                ((evenFactSum k : ℝ) / (φ k : ℝ)) * Real.log 4 +
                ((oddFactSum (k + 1) : ℝ) / (φ k : ℝ)) * Real.log 3)
            atTop (𝓝 (0 * Real.log 5 + 0 * Real.log 4 + 1 * Real.log 3)) :=
        ((hk_div.mul_const _).add (heven_div.mul_const _)).add (hodd_div.mul_const _)
      rw [zero_mul, zero_mul, zero_add, zero_add, one_mul] at hcomb
      refine hcomb.congr' ?_
      filter_upwards with k
      dsimp only [φ]
      rw [separationSeq_odd_interval (factPartialSum_strictMono (by omega)) le_rfl,
        factPartialSum_two_mul_add_one, Nat.add_sub_cancel,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    rw [lowerGrowthRate_def]
    calc
      EReal.exp (liminf (fun n : ℕ ↦ ((Real.log (separationSeq n) / n : ℝ) : EReal)) atTop) ≤
          EReal.exp ((Real.log 3 : ℝ) : EReal) :=
        EReal.exp_monotone
          (liminf_ereal_le_of_subseq_tendsto (tendsto_factPartialSum_add 1) hsubseq)
      _ = 3 := by rw [ereal_exp_coe_log (by norm_num)]; norm_num
  exact le_antisymm hhi hlo

private def sepHalfIdx (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m)) / 2

private lemma sepHalfIdx_sq_le {n : ℕ} (hn : 1 ≤ n) : sepHalfIdx n ^ 2 ≤ n := by
  obtain ⟨hm1, hm_lo, _⟩ := sepIndex_spec hn
  rw [sepHalfIdx, ite_eq_right_iff.mpr (fun h0 ↦ by omega)]
  set m := Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m)
  set k := m / 2
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk_sq : k ^ 2 ≤ 1 := by
      rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1 <;> [simp [hk0]; simp [hk1]]
    omega
  · calc
      k ^ 2 ≤ Nat.factorial (k + 1) := sq_le_factorial_succ k
      _ ≤ factPartialSum (k + 1) := factorial_le_factPartialSum (by omega)
      _ ≤ factPartialSum (m - 1) := factPartialSum_strictMono.monotone (by omega)
      _ ≤ n := hm_lo.le

private lemma separationSeq_le_five_pow_mul_four_pow {n : ℕ} (hn : 1 ≤ n) :
    separationSeq n ≤ (5 : ℝ) ^ sepHalfIdx n * (4 : ℝ) ^ n := by
  obtain ⟨hm1, hm_lo, _⟩ := sepIndex_spec hn
  set m := Nat.find (⟨n, le_factPartialSum n⟩ : ∃ m : ℕ, n ≤ factPartialSum m)
  rw [show sepHalfIdx n = m / 2 by rw [sepHalfIdx, ite_eq_right_iff.mpr (fun h0 ↦ by omega)],
    separationSeq_def, ite_eq_right_iff.mpr (fun h0 ↦ by omega)]
  dsimp only
  change (if m % 2 = 0 then
    (5 : ℝ) ^ (m / 2 - 1) * (4 : ℝ) ^ (n - oddFactSum (m / 2)) * (3 : ℝ) ^ oddFactSum (m / 2)
    else
    (5 : ℝ) ^ (m / 2) * (4 : ℝ) ^ evenFactSum (m / 2) *
      (3 : ℝ) ^ (n - evenFactSum (m / 2))) ≤
    (5 : ℝ) ^ (m / 2) * (4 : ℝ) ^ n
  split_ifs with hev
  · set k := m / 2
    have hodd_le : oddFactSum k ≤ n := by
      have := oddFactSum_le_factPartialSum_odd (by omega : 1 ≤ k)
      rw [show 2 * k - 1 = m - 1 by omega] at this
      exact le_trans this hm_lo.le
    calc
      (5 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (n - oddFactSum k) * (3 : ℝ) ^ oddFactSum k ≤
          (5 : ℝ) ^ k * (4 : ℝ) ^ (n - oddFactSum k) * (4 : ℝ) ^ oddFactSum k := by
        gcongr <;> [norm_num; omega; norm_num]
      _ = (5 : ℝ) ^ k * (4 : ℝ) ^ n := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hodd_le]
  · set k := m / 2
    have heven_le : evenFactSum k ≤ n := by
      have := evenFactSum_le_factPartialSum_even k
      rw [show 2 * k = m - 1 by omega] at this
      exact le_trans this hm_lo.le
    calc
      (5 : ℝ) ^ k * (4 : ℝ) ^ evenFactSum k * (3 : ℝ) ^ (n - evenFactSum k) ≤
          (5 : ℝ) ^ k * (4 : ℝ) ^ evenFactSum k * (4 : ℝ) ^ (n - evenFactSum k) := by
        gcongr; norm_num
      _ = (5 : ℝ) ^ k * (4 : ℝ) ^ n := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' heven_le]

private lemma tendsto_sepHalfIdx_div_nat :
    Tendsto (fun n : ℕ ↦ (sepHalfIdx n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε ^ 2)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hN₀_lt : 1 / ε ^ 2 < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hn)
  have hsq : (sepHalfIdx n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast sepHalfIdx_sq_le hn1
  have hsq_lt : (sepHalfIdx n : ℝ) ^ 2 < (ε * (n : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) < ε ^ 2 * (n : ℝ) := by
      rw [mul_comm]; exact (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN₀_lt
    calc
      (sepHalfIdx n : ℝ) ^ 2 ≤ (n : ℝ) := hsq
      _ = 1 * (n : ℝ) := (one_mul _).symm
      _ < (ε ^ 2 * (n : ℝ)) * (n : ℝ) := mul_lt_mul_of_pos_right h1 hn_pos
      _ = (ε * (n : ℝ)) ^ 2 := by ring
  have hlt : (sepHalfIdx n : ℝ) < ε * (n : ℝ) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hn_pos).mpr hlt

/-- The separation sequence has upper exponential growth rate `B = 4`. -/
theorem upperGrowthRate_separationSeq : upperGrowthRate separationSeq = 4 := by
  have hlo : (4 : ℝ≥0∞) ≤ upperGrowthRate separationSeq := by
    let ψ : ℕ → ℕ := fun k ↦ factPartialSum (2 * k)
    have hψ_tend : Tendsto ψ atTop atTop := by simpa using tendsto_factPartialSum_add 0
    have hk_div : Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) / (ψ k : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
        (tendsto_nat_div_factPartialSum (f := fun k ↦ 2 * k) (fun k hk ↦ by omega))
      filter_upwards with k
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      gcongr
    have hodd_div : Tendsto (fun k : ℕ ↦ (oddFactSum k : ℝ) / (ψ k : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ tendsto_div_nat_cast
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hnum : (oddFactSum k : ℝ) ≤ 2 * (Nat.factorial (2 * k - 1) : ℝ) := by
        exact_mod_cast (oddFactSum_le_factPartialSum_odd hk).trans
          (factPartialSum_le_two_mul_factorial (by omega))
      have hden : (2 * (k : ℝ)) * (Nat.factorial (2 * k - 1) : ℝ) ≤ (ψ k : ℝ) := by
        exact_mod_cast (by
          rw [Nat.mul_factorial_pred (by omega)]; exact factorial_le_factPartialSum (by omega) :
          (2 * k) * Nat.factorial (2 * k - 1) ≤ ψ k)
      have hfac_pos : (0 : ℝ) < Nat.factorial (2 * k - 1) := by
        exact_mod_cast Nat.factorial_pos (2 * k - 1)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hψ_pos : (0 : ℝ) < ψ k := lt_of_lt_of_le (mul_pos (by positivity) hfac_pos) hden
      rw [div_le_div_iff₀ hψ_pos hk_pos, one_mul]
      nlinarith
    have heven_div : Tendsto (fun k : ℕ ↦ (evenFactSum k : ℝ) / (ψ k : ℝ)) atTop (𝓝 1) :=
      tendsto_one_sub_div (fun k hk ↦ le_trans (by omega) (le_factPartialSum (2 * k)))
        factPartialSum_two_mul hodd_div
    have hsubseq :
        Tendsto (fun k : ℕ ↦ Real.log (separationSeq (ψ k)) / (ψ k : ℝ)) atTop
          (𝓝 (Real.log 4)) := by
      have hcomb :
          Tendsto
            (fun k : ℕ ↦
              (((k - 1 : ℕ) : ℝ) / (ψ k : ℝ)) * Real.log 5 +
                ((evenFactSum k : ℝ) / (ψ k : ℝ)) * Real.log 4 +
                ((oddFactSum k : ℝ) / (ψ k : ℝ)) * Real.log 3)
            atTop (𝓝 (0 * Real.log 5 + 1 * Real.log 4 + 0 * Real.log 3)) :=
        ((hk_div.mul_const _).add (heven_div.mul_const _)).add (hodd_div.mul_const _)
      rw [zero_mul, one_mul, zero_mul, zero_add, add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [separationSeq_even_endpoint hk, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    rw [upperGrowthRate_def]
    calc
      (4 : ℝ≥0∞) = EReal.exp ((Real.log 4 : ℝ) : EReal) := by
        rw [ereal_exp_coe_log (by norm_num)]; norm_num
      _ ≤ EReal.exp (limsup (fun n : ℕ ↦ ((Real.log (separationSeq n) / n : ℝ) : EReal)) atTop) :=
        EReal.exp_monotone (le_limsup_ereal_of_subseq_tendsto hψ_tend hsubseq)
  have hhi : upperGrowthRate separationSeq ≤ 4 := by
    have hev :
        ∀ᶠ n : ℕ in atTop,
          Real.log (separationSeq n) / (n : ℝ) ≤
            ((sepHalfIdx n : ℝ) / (n : ℝ)) * Real.log 5 + Real.log 4 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog :
          Real.log (separationSeq n) ≤
            (sepHalfIdx n : ℝ) * Real.log 5 + (n : ℝ) * Real.log 4 := by
        calc
          Real.log (separationSeq n) ≤ Real.log ((5 : ℝ) ^ sepHalfIdx n * (4 : ℝ) ^ n) :=
            Real.log_le_log (separationSeq_pos n hn) (separationSeq_le_five_pow_mul_four_pow hn)
          _ = (sepHalfIdx n : ℝ) * Real.log 5 + (n : ℝ) * Real.log 4 := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      calc
        Real.log (separationSeq n) / (n : ℝ) ≤
            ((sepHalfIdx n : ℝ) * Real.log 5 + (n : ℝ) * Real.log 4) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
        _ = ((sepHalfIdx n : ℝ) / (n : ℝ)) * Real.log 5 + Real.log 4 := by
          field_simp [hn_pos.ne']
    have htend :
        Tendsto (fun n : ℕ ↦ ((sepHalfIdx n : ℝ) / (n : ℝ)) * Real.log 5 + Real.log 4)
          atTop (𝓝 (Real.log 4)) := by
      simpa using (tendsto_sepHalfIdx_div_nat.mul_const (Real.log 5)).add tendsto_const_nhds
    rw [upperGrowthRate_def]
    calc
      EReal.exp (limsup (fun n : ℕ ↦ ((Real.log (separationSeq n) / n : ℝ) : EReal)) atTop) ≤
          EReal.exp ((Real.log 4 : ℝ) : EReal) :=
        EReal.exp_monotone (limsup_ereal_le_of_eventually_le_tendsto hev htend)
      _ = 4 := by rw [ereal_exp_coe_log (by norm_num)]; norm_num
  exact le_antisymm hhi hlo

/-- The separation sequence has consecutive-ratio upper growth rate `β = 15`. -/
theorem seqRatioGrowthRate_separationSeq : seqRatioGrowthRate separationSeq = 15 := by
  have hlo : (15 : ℝ≥0∞) ≤ seqRatioGrowthRate separationSeq := by
    rw [seqRatioGrowthRate_def]
    refine le_limsup_of_frequently_le' (frequently_atTop.mpr fun N ↦ ?_)
    set k : ℕ := max N 1
    set n : ℕ := factPartialSum (2 * k)
    have hn_ge : N ≤ n := le_trans (by omega : N ≤ 2 * k) (le_factPartialSum (2 * k))
    have hpos : 0 < separationSeq n :=
      separationSeq_pos n (le_trans (by omega : 1 ≤ 2 * k) (le_factPartialSum (2 * k)))
    refine ⟨n, hn_ge, ?_⟩
    rw [separationSeq_succ_even_endpoint (le_max_right N 1), mul_div_cancel_right₀ _ hpos.ne']
    norm_num
  have hhi : seqRatioGrowthRate separationSeq ≤ 15 := by
    rw [seqRatioGrowthRate_def]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < separationSeq n := separationSeq_pos n hn
    have hdiv_le : separationSeq (n + 1) / separationSeq n ≤ 15 := by
      rcases separationSeq_succ_mul hn with h3 | h4 | h15
      · rw [h3, mul_div_cancel_right₀ _ hpos.ne']; norm_num
      · rw [h4, mul_div_cancel_right₀ _ hpos.ne']; norm_num
      · rw [h15, mul_div_cancel_right₀ _ hpos.ne']
    exact (ENNReal.ofReal_le_ofReal hdiv_le).trans_eq (by norm_num)
  exact le_antisymm hhi hlo

end SeparationExample

end Papers.arxiv_2110_00787
