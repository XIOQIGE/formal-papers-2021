module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Leroux, "State Complexity of
   Protocols With Leaders", arXiv:2109.15171, https://arxiv.org/abs/2109.15171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2109_15171.Examples
public import Papers.arxiv_2109_15171.MainTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic State Complexity Lower Bound (`cor:main`) and Non-Vacuity Witnesses

This module formalizes Corollary 2 (`cor:main`, `main.tex:226-235`) of Jérôme Leroux, *"State
Complexity of Protocols With Leaders"* (`arXiv:2109.15171`), together with intended-domain
non-vacuity witnesses instantiating Theorem 1 on Examples 1 and 2.

## Main results

* `state_complexity_asymptotic_explicit` (`main.tex:233`): for `0 < h < 1 / 2` and `m ≥ 1`, all
  sufficiently large `n` satisfy
  `((log (log n) - log (log (10 · m))) / log 2)^h - 2 ≤ |P|`.
* `state_complexity_asymptotic` (`cor:main`, `main.tex:226-235`): for every `h < 1 / 2` and `m ≥ 1`,
  the number of states of any protocol stably computing `φ_{i ≥ n}` with interaction-width at most
  `m` and at most `m` leaders is `Ω((log log n)^h)`.
* `state_complexity_nonvacuous`: intended-domain non-vacuity witness instantiating
  `state_complexity_lower_bound` on `example1Protocol` and `example2Protocol`.
-/

public section

namespace Papers.arxiv_2109_15171

universe u

/-! ### Corollary 2 (`cor:main`, `main.tex:226-235`) -/

/-- Helper: `1 < Real.log (10 * m)` for every `m ≥ 1`. -/
private theorem one_lt_log_ten_mul {m : ℕ} (hm : 1 ≤ m) :
    1 < Real.log (10 * (m : ℝ)) := by
  have hexp : Real.exp 1 < 10 * (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    linarith
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (10 * (m : ℝ)) := Real.log_lt_log (Real.exp_pos 1) hexp

/-- Helper: for any `ε > 0`, there exists `D₀ ≥ 2` such that every natural `d ≥ D₀` satisfies
`Real.log d ≤ Real.log 2 * (d + 2) ^ ε`. -/
private theorem exists_nat_log_le_log_two_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ d : ℕ, D₀ ≤ d →
      Real.log (d : ℝ) ≤ Real.log 2 * ((d + 2 : ℕ) : ℝ) ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlittle := (isLittleO_log_rpow_atTop hε).bound hlog2
  rw [Filter.eventually_atTop] at hlittle
  rcases hlittle with ⟨X, hX⟩
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max X 2)
  have hD₀_ge2 : 2 ≤ D₀ := by
    have : (2 : ℝ) < (D₀ : ℝ) := lt_of_le_of_lt (le_max_right X 2) hD₀
    exact Nat.le_of_lt (Nat.cast_lt.mp this)
  refine ⟨D₀, hD₀_ge2, fun d hd ↦ ?_⟩
  have hXle : X ≤ (d : ℝ) :=
    le_trans (le_max_left X 2) (le_trans (le_of_lt hD₀) (Nat.cast_le.mpr hd))
  have hdpos : (1 : ℝ) ≤ (d : ℝ) := by
    have : 1 ≤ d := by omega
    exact Nat.one_le_cast.mpr this
  have hbound := hX (d : ℝ) hXle
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hdpos),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) ε)] at hbound
  have hrpow_le : (d : ℝ) ^ ε ≤ ((d + 2 : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow (by linarith) (by push_cast; linarith) (le_of_lt hε)
  exact le_trans hbound (mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hlog2))

/-- Explicit inequality from the proof of Corollary 2 (`main.tex:233`): for any `0 < h < 1 / 2`
and `m ≥ 1`, there exists `N : ℕ` such that every protocol stably computing `φ_{i ≥ n}` (`n ≥ N`)
with interaction-width at most `m` and at most `m` leaders satisfies
`((log (log n) - log (log (10 * m))) / log 2)^h - 2 ≤ |P|`. -/
theorem state_complexity_asymptotic_explicit {h : ℝ} (hh0 : 0 < h) (hh : h < 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ N : ℕ, 10 ≤ N ∧
      ∀ {P : Type u} [Fintype P] (prot : Protocol P) {i : P} (hi : i ∈ prot.initial) {n : ℕ},
        N ≤ n →
        prot.interactionWidth ≤ (m : ℕ∞) →
        prot.leaderCount ≤ m →
        prot.StablyComputes (countingPredicate prot.initial i hi n) →
        ((Real.log (Real.log (n : ℝ)) - Real.log (Real.log (10 * (m : ℝ)))) / Real.log 2) ^ h - 2 ≤
          (Fintype.card P : ℝ) := by
  let ε : ℝ := 1 / h - 2
  have hε : 0 < ε := by
    dsimp [ε]
    have h1 : (2 : ℝ) < 1 / h := by
      rw [lt_div_iff₀ hh0]
      linarith
    linarith
  have h2ε : 2 + ε = 1 / h := by dsimp [ε]; ring
  rcases exists_nat_log_le_log_two_mul_rpow hε with ⟨D₀, hD₀_ge2, hD₀⟩
  let N := max 10 ((10 * m) ^ (D₀ ^ ((D₀ + 2) ^ 2)) + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro P _ prot i hi n hn hwidth hlead hcomp
  have hfin : prot.HasFiniteWidth := by
    rw [Protocol.interactionWidth_eq, interactionWidth_le_iff] at hwidth
    exact Protocol.hasFiniteWidth_iff.mpr (hasFiniteWidth_iff.mpr ⟨m, hwidth⟩)
  have hw_le : prot.finiteWidth hfin ≤ m := by
    rw [← Protocol.coe_finiteWidth prot hfin, Nat.cast_le] at hwidth
    exact hwidth
  have hmain := state_complexity_lower_bound prot hfin hi hcomp
  set d := Fintype.card P
  have hbase : 4 + 4 * prot.finiteWidth hfin + 2 * prot.leaderCount ≤ 10 * m := by omega
  have hn_le : n ≤ (10 * m) ^ (d ^ ((d + 2) ^ 2)) :=
    le_trans hmain (Nat.pow_le_pow_left hbase _)
  have hd_ge : D₀ ≤ d := by
    by_contra hlt
    push Not at hlt
    have h1 : d ^ ((d + 2) ^ 2) ≤ D₀ ^ ((D₀ + 2) ^ 2) := by
      have hexp : (d + 2) ^ 2 ≤ (D₀ + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hlt) _)
        (Nat.pow_le_pow_right (by omega) hexp)
    have h2 : (10 * m) ^ (d ^ ((d + 2) ^ 2)) ≤ (10 * m) ^ (D₀ ^ ((D₀ + 2) ^ 2)) :=
      Nat.pow_le_pow_right (by omega) h1
    have h3 : (10 * m) ^ (D₀ ^ ((D₀ + 2) ^ 2)) + 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hd_pos : 1 ≤ d := by omega
  have hlog_d_le := hD₀ d hd_ge
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog10m : 1 < Real.log (10 * (m : ℝ)) := one_lt_log_ten_mul hm
  have h10m_pos : (0 : ℝ) < 10 * (m : ℝ) := by positivity
  have hn_ge10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have hlog_n_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_real : (n : ℝ) ≤ (10 * (m : ℝ)) ^ (d ^ ((d + 2) ^ 2)) := by
    exact_mod_cast hn_le
  have hlog1 : Real.log (n : ℝ) ≤ ((d ^ ((d + 2) ^ 2) : ℕ) : ℝ) * Real.log (10 * (m : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hn_real
    rwa [Real.log_pow] at h1
  have hdpow_pos : (0 : ℝ) < ((d ^ ((d + 2) ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ hd_pos
  have hlog2_ineq : Real.log (Real.log (n : ℝ)) ≤
      Real.log ((d ^ ((d + 2) ^ 2) : ℕ) : ℝ) + Real.log (Real.log (10 * (m : ℝ))) := by
    have h1 := Real.log_le_log hlog_n_pos hlog1
    rwa [Real.log_mul (ne_of_gt hdpow_pos) (ne_of_gt (lt_trans zero_lt_one hlog10m))] at h1
  have hlog_dpow : Real.log ((d ^ ((d + 2) ^ 2) : ℕ) : ℝ) ≤
      Real.log 2 * ((d + 2 : ℕ) : ℝ) ^ (2 + ε) := by
    rw [Nat.cast_pow, Real.log_pow]
    have hcast : (((d + 2) ^ 2 : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) ^ (2 : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_two]
    calc
      (((d + 2) ^ 2 : ℕ) : ℝ) * Real.log (d : ℝ)
          ≤ (((d + 2) ^ 2 : ℕ) : ℝ) * (Real.log 2 * ((d + 2 : ℕ) : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hlog_d_le (Nat.cast_nonneg _)
      _ = Real.log 2 * (((d + 2 : ℕ) : ℝ) ^ (2 : ℝ) * ((d + 2 : ℕ) : ℝ) ^ ε) := by
        rw [hcast]; ring
      _ = Real.log 2 * ((d + 2 : ℕ) : ℝ) ^ (2 + ε) := by
        rw [← Real.rpow_add (by positivity)]
  have hdiv_le : (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (10 * (m : ℝ)))) / Real.log 2 ≤
      ((d + 2 : ℕ) : ℝ) ^ (1 / h) := by
    rw [div_le_iff₀ hlog2, ← h2ε]
    linarith
  have hn_ge_10m : (10 * (m : ℝ)) ≤ (n : ℝ) := by
    have h1 : 1 ≤ D₀ ^ ((D₀ + 2) ^ 2) := Nat.one_le_pow _ _ (by omega)
    have h2 : 10 * m ≤ (10 * m) ^ (D₀ ^ ((D₀ + 2) ^ 2)) := le_self_pow₀ (by omega) (by omega)
    have h3 : (10 * m) ^ (D₀ ^ ((D₀ + 2) ^ 2)) + 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast (by omega : 10 * m ≤ n)
  have hll_ge : Real.log (Real.log (10 * (m : ℝ))) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (lt_trans zero_lt_one hlog10m) (Real.log_le_log h10m_pos hn_ge_10m)
  have hnum : 0 ≤ (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (10 * (m : ℝ)))) /
      Real.log 2 := div_nonneg (by linarith) (le_of_lt hlog2)
  have hd2_nonneg : (0 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow_h :
      ((Real.log (Real.log (n : ℝ)) - Real.log (Real.log (10 * (m : ℝ)))) / Real.log 2) ^ h ≤
        ((d + 2 : ℕ) : ℝ) := by
    calc
      ((Real.log (Real.log (n : ℝ)) - Real.log (Real.log (10 * (m : ℝ)))) / Real.log 2) ^ h
          ≤ (((d + 2 : ℕ) : ℝ) ^ (1 / h)) ^ h := Real.rpow_le_rpow hnum hdiv_le (le_of_lt hh0)
      _ = ((d + 2 : ℕ) : ℝ) ^ ((1 / h) * h) := (Real.rpow_mul hd2_nonneg _ _).symm
      _ = ((d + 2 : ℕ) : ℝ) := by rw [one_div_mul_cancel (ne_of_gt hh0), Real.rpow_one]
  push_cast at hpow_h
  linarith

/-- Corollary 2 (`cor:main`, `main.tex:226-235`): for every `h < 1 / 2` and `m ≥ 1`, there exist
`c > 0` and `N : ℕ` such that every protocol stably computing `φ_{i ≥ n}` (`n ≥ N`) with
interaction-width at most `m` and at most `m` leaders has at least `c · (log (log n))^h` states. -/
theorem state_complexity_asymptotic {h : ℝ} (hh : h < 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧
      ∀ {P : Type u} [Fintype P] (prot : Protocol P) {i : P} (hi : i ∈ prot.initial) {n : ℕ},
        N ≤ n →
        prot.interactionWidth ≤ (m : ℕ∞) →
        prot.leaderCount ≤ m →
        prot.StablyComputes (countingPredicate prot.initial i hi n) →
        c * (Real.log (Real.log (n : ℝ))) ^ h ≤ (Fintype.card P : ℝ) := by
  by_cases hh0 : h ≤ 0
  · -- When `h ≤ 0`, for `n ≥ 27` we have `log (log n) ≥ 1`, so `(log (log n))^h ≤ 1 ≤ |P|`.
    refine ⟨1, 27, zero_lt_one, ?_⟩
    intro P _ prot i _ n hn _ _ _
    have hlog_ge : 1 ≤ Real.log (Real.log (n : ℝ)) := by
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp_exp : Real.exp (Real.exp 1) ≤ (n : ℝ) := by
        have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr hexp1
        have h2 : Real.exp 3 < 27 := by
          have : Real.exp 3 = (Real.exp 1) ^ 3 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          have hpos := Real.exp_pos 1
          nlinarith [sq_nonneg (Real.exp 1)]
        have h3 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h1 : Real.exp 1 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_exp (Real.exp 1)]
        exact Real.log_le_log (Real.exp_pos _) hexp_exp
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h1
    have hrpow_le1 : (Real.log (Real.log (n : ℝ))) ^ h ≤ 1 := by
      calc
        (Real.log (Real.log (n : ℝ))) ^ h ≤ (Real.log (Real.log (n : ℝ))) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog_ge hh0
        _ = 1 := Real.rpow_zero _
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card P : ℝ) :=
      Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    linarith
  · -- Main case `0 < h < 1 / 2`.
    push Not at hh0
    rcases state_complexity_asymptotic_explicit.{u} hh0 hh hm with ⟨N₁, _hN₁_ge10, hExpl⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let c₀ : ℝ := (1 / (2 * Real.log 2)) ^ h
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) h
    let c : ℝ := c₀ / 2
    have hc_pos : 0 < c := by positivity
    have hT : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    let M : ℝ := max (2 * Real.log (Real.log (10 * (m : ℝ)))) (max 1 ((4 / c₀) ^ (1 / h)))
    have hEv := hT.eventually (Filter.eventually_ge_atTop M)
    rw [Filter.eventually_atTop] at hEv
    rcases hEv with ⟨X, hX⟩
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt X
    let N := max N₁ N₂
    refine ⟨c, N, hc_pos, ?_⟩
    intro P _ prot i hi n hn hwidth hlead hcomp
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hbound := hExpl prot hi hn1 hwidth hlead hcomp
    have hM_le : M ≤ Real.log (Real.log (n : ℝ)) :=
      hX (n : ℝ) (le_trans (le_of_lt hN₂) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)))
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by
      have : (1 : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hhalf : Real.log (Real.log (n : ℝ)) / 2 ≤
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log (10 * (m : ℝ))) := by
      have : 2 * Real.log (Real.log (10 * (m : ℝ))) ≤ Real.log (Real.log (n : ℝ)) :=
        le_trans (le_max_left _ _) hM_le
      linarith
    have hdiv_ge : (1 / (2 * Real.log 2)) * Real.log (Real.log (n : ℝ)) ≤
        (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (10 * (m : ℝ)))) / Real.log 2 := by
      have : (1 / (2 * Real.log 2)) * Real.log (Real.log (n : ℝ)) =
          (Real.log (Real.log (n : ℝ)) / 2) / Real.log 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hhalf (le_of_lt hlog2)
    have hpow_ge : c₀ * (Real.log (Real.log (n : ℝ))) ^ h ≤
        ((Real.log (Real.log (n : ℝ)) - Real.log (Real.log (10 * (m : ℝ)))) / Real.log 2) ^ h := by
      have hmul : c₀ * (Real.log (Real.log (n : ℝ))) ^ h =
          ((1 / (2 * Real.log 2)) * Real.log (Real.log (n : ℝ))) ^ h := by
        dsimp [c₀]
        rw [Real.mul_rpow (by positivity) (le_of_lt hll_pos)]
      rw [hmul]
      exact Real.rpow_le_rpow (by positivity) hdiv_ge (le_of_lt hh0)
    have hge4 : 4 ≤ c₀ * (Real.log (Real.log (n : ℝ))) ^ h := by
      have h1 : (4 / c₀) ^ (1 / h) ≤ Real.log (Real.log (n : ℝ)) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM_le)
      have h2 : 4 / c₀ ≤ (Real.log (Real.log (n : ℝ))) ^ h := by
        calc
          4 / c₀ = ((4 / c₀) ^ (1 / h)) ^ h := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hh0), Real.rpow_one]
          _ ≤ (Real.log (Real.log (n : ℝ))) ^ h :=
            Real.rpow_le_rpow (by positivity) h1 (le_of_lt hh0)
      rwa [div_le_iff₀' hc₀_pos] at h2
    dsimp [c]
    linarith

/-! ### Non-Vacuity Witnesses on Intended-Domain Protocols -/

/-- Intended-domain non-vacuity witness showing that the hypotheses of
`state_complexity_lower_bound` are jointly satisfied by both Example 1 (`2`-state protocol with
width `n` and `0` leaders) and Example 2 (`6`-state protocol with width `≤ 2` and `n` leaders). -/
theorem state_complexity_nonvacuous (n : ℕ) (hn : 0 < n) :
    (∃ (hfin₁ : (example1Protocol n).HasFiniteWidth),
      (example1Protocol n).StablyComputes
        (countingPredicate (example1Protocol n).initial TwoState.init (Set.mem_singleton _) n) ∧
      n ≤ (4 + 4 * (example1Protocol n).finiteWidth hfin₁ +
          2 * (example1Protocol n).leaderCount) ^
        (Fintype.card TwoState ^ (Fintype.card TwoState + 2) ^ 2)) ∧
    (∃ (hfin₂ : (example2Protocol n).HasFiniteWidth),
      (example2Protocol n).StablyComputes
        (countingPredicate (example2Protocol n).initial SixState.i (Set.mem_singleton _) n) ∧
      n ≤ (4 + 4 * (example2Protocol n).finiteWidth hfin₂ +
          2 * (example2Protocol n).leaderCount) ^
        (Fintype.card SixState ^ (Fintype.card SixState + 2) ^ 2)) := by
  have hfin₁ : (example1Protocol n).HasFiniteWidth := by
    have hw := example1Protocol_interactionWidth hn
    have hle : (example1Protocol n).interactionWidth ≤ (n : ℕ∞) := le_of_eq hw
    rw [Protocol.interactionWidth_eq, interactionWidth_le_iff] at hle
    exact Protocol.hasFiniteWidth_iff.mpr (hasFiniteWidth_iff.mpr ⟨n, hle⟩)
  have hcomp₁ := example1Protocol_stablyComputes hn
  have hfin₂ : (example2Protocol n).HasFiniteWidth := by
    have hle := example2Protocol_width_le_two n
    rw [Protocol.interactionWidth_eq, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl,
      interactionWidth_le_iff] at hle
    exact Protocol.hasFiniteWidth_iff.mpr (hasFiniteWidth_iff.mpr ⟨2, hle⟩)
  have hcomp₂ := example2Protocol_stablyComputes hn
  exact ⟨⟨hfin₁, hcomp₁, state_complexity_lower_bound _ hfin₁ (Set.mem_singleton _) hcomp₁⟩,
    ⟨hfin₂, hcomp₂, state_complexity_lower_bound _ hfin₂ (Set.mem_singleton _) hcomp₂⟩⟩

end Papers.arxiv_2109_15171
