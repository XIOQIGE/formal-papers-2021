module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "Exact
   Limit Theorems for Restricted Integer Partitions", arXiv:2104.02692,
   https://arxiv.org/abs/2104.02692. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.Restricted
public import Papers.arxiv_2104_02692.Defs

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2104_02692.RestrictedBoltzmann

/-!
# Erdős's Limit Theorem and Nathanson's Density Bounds for Restricted Partitions

This module formalizes Erdős's asymptotic limit theorem and Nathanson's lower- and upper-density
inequalities for the restricted integer partition function $p_A(n)$ from Section 1
(``) of *Exact Limit Theorems for Restricted Integer Partitions* by Asaf Cohen
Antonir and Asaf Shapira (`arXiv:2104.02692v1`), proved under standard Lean axioms.

## Main declarations

- **Upper-density asymptotic bounds**:
  `Papers.arxiv_2104_02692.limsup_log_restrictedCount_div_sqrt_le`,
  `Papers.arxiv_2104_02692.limsup_log_restrictedCount_div_log_partition_le_one`.
- **Lower-density asymptotic bounds and combined Nathanson inequalities (``)**:
  `Papers.arxiv_2104_02692.le_liminf_log_restrictedCount_div_sqrt`,
  `Papers.arxiv_2104_02692.one_le_liminf_log_restrictedCount_div_log_partition`,
  `Papers.arxiv_2104_02692.nathanson_liminf_and_limsup_bounds`.
- **Erdős's asymptotic limit theorems (``)**:
  `Papers.arxiv_2104_02692.erdos_tendsto_log_restrictedCount_div_sqrt`,
  `Papers.arxiv_2104_02692.erdos_tendsto_log_restrictedCount_div_log_partition`.
- **Non-vacuity witness**:
  `Papers.arxiv_2104_02692.nathanson_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (``):
- `\eqref{eqErdos1}`: `Papers.arxiv_2104_02692.erdos_tendsto_log_restrictedCount_div_sqrt`,
  `Papers.arxiv_2104_02692.erdos_tendsto_log_restrictedCount_div_log_partition`.
- `\eqref{Nathan1}`: `Papers.arxiv_2104_02692.limsup_log_restrictedCount_div_sqrt_le`,
  `Papers.arxiv_2104_02692.limsup_log_restrictedCount_div_log_partition_le_one`,
  `Papers.arxiv_2104_02692.le_liminf_log_restrictedCount_div_sqrt`,
  `Papers.arxiv_2104_02692.one_le_liminf_log_restrictedCount_div_log_partition`,
  `Papers.arxiv_2104_02692.nathanson_liminf_and_limsup_bounds`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Dynamics Filter Nat.Partition ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Upper-Density Bound (`Filter.limsup`) -/

section UpperDensityBound

private lemma two_mul_sqrt_pi_sq_div_six (x : ℝ) :
    2 * Real.sqrt (x * Real.pi ^ 2 / 6) = Real.pi * Real.sqrt (2 * x / 3) := by
  rw [show (2 : ℝ) * Real.sqrt (x * Real.pi ^ 2 / 6) =
      Real.sqrt 4 * Real.sqrt (x * Real.pi ^ 2 / 6) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    ← Real.sqrt_mul (by norm_num),
    show (4 : ℝ) * (x * Real.pi ^ 2 / 6) = Real.pi ^ 2 * (2 * x / 3) by ring,
    Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]

private lemma log_restrictedCount_le_add_sum (A : Set ℕ) [DecidablePred (· ∈ A)]
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.log (restrictedCount A n : ℝ) ≤ t * (n : ℝ) +
      ∑ j ∈ Finset.range n, if j + 1 ∈ A then -Real.log (1 - Real.exp (-t * (j + 1))) else 0 := by
  rcases Nat.eq_zero_or_pos (restrictedCount A n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    refine _root_.add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs <;> [exact neg_log_boltzmann_nonneg ht j; exact le_rfl]
  · let B : Set ℕ := A ∩ Set.Icc 1 n
    have hterm_le : (restrictedCount A n : ℝ) * Real.exp (-t * n) ≤ restrictedBoltzmannZ B t := by
      rw [← restrictedCount_inter_Icc A n, restrictedBoltzmannZ_def]
      exact (summable_restrictedBoltzmannZ B ht).le_tsum n fun _ _ ↦ by positivity
    have hlog := Real.log_le_log (mul_pos (Nat.cast_pos.mpr hpos) (Real.exp_pos _)) hterm_le
    rw [Real.log_mul (Nat.cast_pos.mpr hpos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    refine (by linarith : Real.log (restrictedCount A n : ℝ) ≤
      t * (n : ℝ) + Real.log (restrictedBoltzmannZ B t)).trans_eq ?_
    classical
    rw [log_restrictedBoltzmannZ_eq_tsum B ht, tsum_eq_sum (s := Finset.range n) fun j hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      simp [show j + 1 ∉ B from fun h ↦ by have := h.2.2; omega]]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    have hj_iff : j + 1 ∈ B ↔ j + 1 ∈ A := ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega, by omega⟩⟩
    by_cases hjA : j + 1 ∈ A <;> simp [hjA, hj_iff.mpr, hj_iff.not.mpr]

private lemma limsup_log_restrictedCount_div_sqrt_le_add_eps (A : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) atTop ≤
      Real.pi * Real.sqrt (2 * (upperNaturalDensity A + ε) / 3) := by
  classical
  let γ := upperNaturalDensity A + ε
  have hγ_pos : 0 < γ := by have := upperNaturalDensity_nonneg A; dsimp only [γ]; linarith
  have hlt_γ : limsup (fun k : ℕ ↦ (prefixCardIcc A k : ℝ) / (k : ℝ)) atTop < γ := by
    rw [← upperNaturalDensity_def]; dsimp only [γ]; linarith
  obtain ⟨N₀, hN₀_raw⟩ := eventually_atTop.mp <|
    eventually_lt_of_limsup_lt hlt_γ (isBoundedUnder_prefixCardIcc_div A)
  have hN₀ : ∀ k ≥ N₀ + 1, (prefixCardIcc A k : ℝ) ≤ γ * (k : ℝ) := fun k hk ↦
    ((div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mp (hN₀_raw k (by omega))).le
  let c : ℝ := Real.pi * Real.sqrt (γ / 6)
  have hc_pos : 0 < c := mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  let err : ℕ → ℝ := fun n ↦ ((N₀ + 1 : ℕ) : ℝ) * 2 * Real.sqrt (2 / c) / Real.sqrt (Real.sqrt n)
  have herr_lim : Tendsto err atTop (nhds 0) := tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  let rhs : ℕ → ℝ := fun n ↦ Real.pi * Real.sqrt (2 * γ / 3) + err n
  have hrhs_lim : Tendsto rhs atTop (nhds (Real.pi * Real.sqrt (2 * γ / 3))) := by
    simpa only [rhs, add_zero] using tendsto_const_nhds.add herr_lim
  have hev_le : ∀ᶠ n : ℕ in atTop, Real.log (restrictedCount A n : ℝ) / Real.sqrt n ≤ rhs n := by
    have ht_small : ∀ᶠ n : ℕ in atTop, c / Real.sqrt n ≤ 1 :=
      ((tendsto_const_nhds (x := c).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually
        (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop (1 : ℕ), ht_small] with n hn1 ht1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    let t : ℝ := c / Real.sqrt n
    have ht_pos : 0 < t := _root_.div_pos hc_pos hsn_pos
    have hlog_le := log_restrictedCount_le_add_sum A ht_pos n
    have hsum_le := sum_ite_mem_le_of_prefixCardIcc_le hγ_pos.le
      (neg_log_boltzmann_nonneg ht_pos) (antitone_neg_log_boltzmann ht_pos) hN₀ n
    have hpart_le : (∑ j ∈ Finset.range n, -Real.log (1 - Real.exp (-t * (j + 1)))) ≤
        Real.pi ^ 2 / (6 * t) := by
      have h1 : (∑ j ∈ Finset.range n, -Real.log (1 - Real.exp (-t * (j + 1)))) ≤
          Real.log (boltzmannZ t) := by
        rw [(log_boltzmannZ ht_pos).1]
        exact (summable_neg_log_boltzmann ht_pos).sum_le_tsum _
          fun j _ ↦ neg_log_boltzmann_nonneg ht_pos j
      exact h1.trans (log_boltzmannZ_le ht_pos)
    have hmain_eq : t * (n : ℝ) + γ * (Real.pi ^ 2 / (6 * t)) =
        Real.pi * Real.sqrt (2 * γ / 3) * Real.sqrt n := by
      have hsq_c : c ^ 2 = γ * Real.pi ^ 2 / 6 := by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have h2c : 2 * c = Real.pi * Real.sqrt (2 * γ / 3) := by
        rw [← Real.sqrt_sq hc_pos.le, hsq_c, two_mul_sqrt_pi_sq_div_six]
      dsimp only [t]
      have ht1_eq : c / Real.sqrt n * (n : ℝ) = c * Real.sqrt n := by
        conv_lhs => enter [2]; rw [← Real.sq_sqrt hn_pos.le]
        field_simp [hsn_pos.ne']
      have ht2_eq : γ * (Real.pi ^ 2 / (6 * (c / Real.sqrt n))) = c * Real.sqrt n := by
        rw [show γ * (Real.pi ^ 2 / (6 * (c / Real.sqrt n))) =
            ((γ * Real.pi ^ 2 / 6) / c) * Real.sqrt n by field_simp [hc_pos.ne', hsn_pos.ne'],
          ← hsq_c, sq, mul_div_cancel_right₀ _ hc_pos.ne']
      rw [ht1_eq, ht2_eq, ← two_mul, ← mul_assoc, h2c]
    have herr_eq : ((N₀ + 1 : ℕ) : ℝ) * (2 * Real.sqrt (2 / t)) / Real.sqrt n = err n := by
      have hss_pos : 0 < Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hsn_pos
      dsimp only [err]; rw [show 2 / t = (2 / c) * Real.sqrt n by
          dsimp only [t]; field_simp [hc_pos.ne', hsn_pos.ne'],
        Real.sqrt_mul (by positivity), ← Real.sq_sqrt hsn_pos.le]
      field_simp [hss_pos.ne']; rw [Real.sqrt_sq hss_pos.le]
    have htot : Real.log (restrictedCount A n : ℝ) ≤ Real.pi * Real.sqrt (2 * γ / 3) * Real.sqrt n +
        ((N₀ + 1 : ℕ) : ℝ) * (2 * Real.sqrt (2 / t)) := by
      simp only [Nat.cast_zero, zero_add, mul_one] at hsum_le
      linarith [_root_.mul_le_mul_of_nonneg_left hpart_le hγ_pos.le,
        _root_.mul_le_mul_of_nonneg_left (neg_log_one_sub_exp_neg_le ht_pos ht1)
          (Nat.cast_nonneg (N₀ + 1))]
    refine (div_le_div_of_nonneg_right htot hsn_pos.le).trans_eq ?_
    dsimp only [rhs]; rw [add_div, mul_div_cancel_right₀ _ hsn_pos.ne', herr_eq]
  exact (limsup_le_limsup hev_le
    (isCoboundedUnder_le_log_restrictedCount_div_sqrt A) hrhs_lim.isBoundedUnder_le).trans_eq
    hrhs_lim.limsup_eq

/-- For every subset $A \subseteq \mathbb{N}$ with upper natural density $\beta = \overline{d}(A)$,
$$\limsup_{n \to \infty} \frac{\log p_A(n)}{\sqrt{n}} \le \pi \sqrt{\frac{2 \beta}{3}}.$$ -/
theorem limsup_log_restrictedCount_div_sqrt_le (A : Set ℕ) :
    limsup (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) atTop ≤
      Real.pi * Real.sqrt (2 * upperNaturalDensity A / 3) := by
  let β := upperNaturalDensity A
  have hinner : Tendsto (fun k : ℕ ↦ 2 * (β + 1 / ((k : ℝ) + 1)) / 3) atTop (nhds (2 * β / 3)) := by
    simpa only [add_zero] using
      (((tendsto_const_nhds (x := β)).add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul
        2).div_const 3
  exact ge_of_tendsto ((Real.continuous_sqrt.continuousAt.tendsto.comp hinner).const_mul Real.pi)
    (Eventually.of_forall fun _ ↦ limsup_log_restrictedCount_div_sqrt_le_add_eps A
      (_root_.div_pos zero_lt_one (by positivity)))

/-- For every subset $A \subseteq \mathbb{N}$ with positive upper natural density
$\beta = \overline{d}(A) > 0$,
$$\limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)} \le 1.$$ -/
theorem limsup_log_restrictedCount_div_log_partition_le_one {A : Set ℕ}
    (hβ : 0 < upperNaturalDensity A) :
    limsup (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
      Real.log (Fintype.card (Nat.Partition ⌊upperNaturalDensity A * (n : ℝ)⌋₊) : ℝ))
      atTop ≤ 1 := by
  let β := upperNaturalDensity A
  have hbound : ∀ k : ℕ, limsup (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
      Real.log (Fintype.card (Nat.Partition ⌊β * (n : ℝ)⌋₊) : ℝ)) atTop ≤
      1 + Real.sqrt 6 / Real.pi * (1 / ((k : ℝ) + 1)) := fun k ↦ by
    let η : ℝ := 1 / ((k : ℝ) + 1)
    have hη : 0 < η := _root_.div_pos zero_lt_one (by positivity)
    let K : ℝ := Real.pi / Real.sqrt 6 + η
    have hlt_lim : limsup (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) atTop <
        2 * K * Real.sqrt β := by
      have heq_main : Real.pi * Real.sqrt (2 * β / 3) =
          2 * (Real.pi / Real.sqrt 6) * Real.sqrt β := by
        rw [two_mul_pi_div_sqrt_six, mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
          show (2 / 3 : ℝ) * β = 2 * β / 3 by ring]
      have : 0 < 2 * η * Real.sqrt β := by positivity
      exact (limsup_log_restrictedCount_div_sqrt_le A).trans_lt
        (by rw [heq_main]; dsimp only [K]; linarith)
    have hev := eventually_lt_of_limsup_lt hlt_lim
      (isBoundedUnder_le_log_restrictedCount_div_sqrt A)
    have hg_le : ∀ᶠ n : ℕ in atTop,
        Real.log (restrictedCount A n : ℝ) ≤ (2 * K + 0) * Real.sqrt (β * (n : ℝ)) := by
      filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
      have h1 := ((div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))).mp hn).le
      rwa [add_zero, Real.sqrt_mul hβ.le, ← mul_assoc]
    refine (limsup_div_log_card_partition_floor_le hβ
      (Eventually.of_forall (log_restrictedCount_nonneg A)) tendsto_const_nhds hg_le).trans_eq ?_
    dsimp only [K]; rw [mul_add]; congr 1
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
  have hlim : Tendsto (fun k : ℕ ↦ 1 + Real.sqrt 6 / Real.pi * (1 / ((k : ℝ) + 1)))
      atTop (nhds 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.sqrt 6 / Real.pi))
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

end UpperDensityBound

/-! ### 2. Lower-Density Bound (`Filter.liminf`) and Erdős–Nathanson Limit Theorems -/

section LowerDensityAndMainTheorems

private lemma antitone_boltzmannMean_term {t : ℝ} (ht : 0 < t) :
    Antitone (fun j : ℕ ↦ ((j + 1 : ℝ)) / (Real.exp (t * (j + 1)) - 1)) := by
  let r : ℝ := Real.exp t
  have hr1 : 1 < r := Real.one_lt_exp_iff.mpr ht
  have hcross : ∀ j : ℕ,
      ((j : ℝ) + 2) * (r ^ (j + 1) - 1) ≤ ((j : ℝ) + 1) * (r ^ (j + 2) - 1) := fun j ↦ by
    induction j with
    | zero => simp only [Nat.cast_zero, zero_add, pow_one]; nlinarith [sq_nonneg (r - 1)]
    | succ j ih =>
      have hnn : 0 ≤ r ^ (j + 1) * ((j : ℝ) + 2) * (r - 1) ^ 2 := by positivity
      have hp2 : r ^ (j + 2) = r ^ (j + 1) * r := pow_succ r (j + 1)
      have hp3 : r ^ (j + 3) = r ^ (j + 1) * r ^ 2 := by rw [pow_succ, hp2]; ring
      rw [show j + 1 + 1 = j + 2 from rfl, show j + 1 + 2 = j + 3 from rfl, hp2, hp3]
      rw [hp2] at ih; push_cast at ih ⊢; nlinarith
  refine antitone_nat_of_succ_le fun j ↦ ?_
  have hexp : ∀ k : ℕ, Real.exp (t * (k + 1)) = r ^ (k + 1) := fun k ↦ by
    dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp j, hexp (j + 1), div_le_div_iff₀
    (sub_pos.mpr (one_lt_pow₀ hr1 (Nat.succ_ne_zero (j + 1))))
    (sub_pos.mpr (one_lt_pow₀ hr1 (Nat.succ_ne_zero j))),
    show (j + 1).succ = j + 2 from rfl, show j.succ = j + 1 from rfl]
  have hc := hcross j; push_cast at hc ⊢; linarith

private lemma exists_small_t_restrictedBoltzmann_bounds {A : Set ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : 2 * ε < lowerAsymptoticDensity A) :
    let α := lowerAsymptoticDensity A
    let c_lo := (α - 2 * ε) * Real.pi ^ 2 / 6
    ∃ t_max : ℝ, 0 < t_max ∧ t_max ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ t_max →
      c_lo ≤ t * Real.log (restrictedBoltzmannZ A t) ∧
        c_lo ≤ t ^ 2 * restrictedBoltzmannMean A t ∧
        t ^ 2 * restrictedBoltzmannMean A t ≤ Real.pi ^ 2 / 6 + 1 ∧
        t ^ 3 * boltzmannVar t ≤ Real.pi ^ 2 / 3 + 1 := by
  classical
  intro α c_lo
  let δ : ℝ := α - ε
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlt_liminf : δ < liminf (fun k : ℕ ↦ (prefixCardIcc A k : ℝ) / (k : ℝ)) atTop := by
    rw [← lowerAsymptoticDensity_eq_liminf_prefixCardIcc A]
    dsimp only [δ, α]; linarith
  obtain ⟨N₀, hN₀_raw⟩ := eventually_atTop.mp <| eventually_lt_of_lt_liminf hlt_liminf
    (isBoundedUnder_of ⟨0, prefixCardIcc_div_nonneg A⟩)
  have hN₀ : ∀ k ≥ N₀ + 1, δ * (k : ℝ) ≤ (prefixCardIcc A k : ℝ) := fun k hk ↦
    ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega))).mp (hN₀_raw k (by omega))).le
  let M₀ : ℝ := δ * ((N₀ + 1 : ℕ) : ℝ)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hZ_pt : ∀ t : ℝ, 0 < t → t ≤ 1 →
      δ * (t * Real.log (boltzmannZ t)) - M₀ * (2 * Real.sqrt (2 * t)) ≤
        t * Real.log (restrictedBoltzmannZ A t) := fun t ht0 ht1 ↦ by
    have hn_le : ∀ n : ℕ, 1 ≤ n →
        δ * (∑ j ∈ Finset.range n, -Real.log (1 - Real.exp (-t * (j + 1)))) -
          M₀ * (-Real.log (1 - Real.exp (-t))) ≤ Real.log (restrictedBoltzmannZ A t) :=
      fun n hn1 ↦ by
        have hab := le_sum_ite_mem_of_le_prefixCardIcc hδ_pos.le
          (neg_log_boltzmann_nonneg ht0) (antitone_neg_log_boltzmann ht0) hN₀ hn1
        simp only [Nat.cast_zero, zero_add, mul_one] at hab
        exact hab.trans (sum_neg_log_le_log_restrictedBoltzmannZ A ht0 n)
    have hs := (summable_neg_log_boltzmann ht0).hasSum.tendsto_sum_nat
    rw [← (log_boltzmannZ ht0).1] at hs
    have hZ_ge := le_of_tendsto ((hs.const_mul δ).sub_const _) (eventually_atTop.mpr ⟨1, hn_le⟩)
    have ht_sqrt : t * (2 * Real.sqrt (2 / t)) = 2 * Real.sqrt (2 * t) := by
      rw [show t * (2 * Real.sqrt (2 / t)) = 2 * Real.sqrt (t ^ 2 * (2 / t)) by
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]; ring]
      congr 2; field_simp [ht0.ne']
    have herr := _root_.mul_le_mul_of_nonneg_left
      (_root_.mul_le_mul_of_nonneg_left (neg_log_one_sub_exp_neg_le ht0 ht1) ht0.le) hM₀_nn
    rw [ht_sqrt] at herr; linarith [_root_.mul_le_mul_of_nonneg_left hZ_ge ht0.le]
  have hM_pt : ∀ t : ℝ, 0 < t →
      δ * (t ^ 2 * boltzmannMean t) - M₀ * t ≤ t ^ 2 * restrictedBoltzmannMean A t := fun t ht0 ↦ by
    have hn_le : ∀ n : ℕ, 1 ≤ n →
        δ * (∑ j ∈ Finset.range n, ((j + 1 : ℝ)) / (Real.exp (t * (j + 1)) - 1)) -
          M₀ * (1 / (Real.exp t - 1)) ≤ restrictedBoltzmannMean A t := fun n hn1 ↦ by
      have hab := le_sum_ite_mem_of_le_prefixCardIcc hδ_pos.le
        (fun _ ↦ div_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
        (antitone_boltzmannMean_term ht0) hN₀ hn1
      simp only [Nat.cast_zero, zero_add, mul_one] at hab
      exact hab.trans (sum_range_ite_le_restrictedBoltzmannMean A ht0 n)
    have hs := (summable_boltzmannMean ht0).hasSum.tendsto_sum_nat; rw [← boltzmannMean_def] at hs
    have hM_ge := le_of_tendsto ((hs.const_mul δ).sub_const _) (eventually_atTop.mpr ⟨1, hn_le⟩)
    have ht_exp : t ^ 2 * (1 / (Real.exp t - 1)) ≤ t := by
      have hexp : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
      rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith [_root_.mul_le_mul_of_nonneg_left hM_ge (sq_nonneg t),
      _root_.mul_le_mul_of_nonneg_left ht_exp hM₀_nn]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim1 : Tendsto
      (fun t : ℝ ↦ δ * (t * Real.log (boltzmannZ t)) - M₀ * (2 * Real.sqrt (2 * t)))
      (𝓝[>] 0) (nhds (δ * (Real.pi ^ 2 / 6))) := by
    have hrt : Tendsto (fun t : ℝ ↦ M₀ * (2 * Real.sqrt (2 * t))) (𝓝[>] 0) (nhds 0) := by
      have hs0 := Real.continuous_sqrt.continuousAt (x := (0 : ℝ)).tendsto.comp
        (by simpa using hid.const_mul 2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (nhds 0))
      rw [Real.sqrt_zero] at hs0; simpa using (hs0.const_mul 2).const_mul M₀
    simpa only [sub_zero] using (tendsto_mul_log_boltzmannZ.const_mul δ).sub hrt
  have hlim2 : Tendsto (fun t : ℝ ↦ δ * (t ^ 2 * boltzmannMean t) - M₀ * t)
      (𝓝[>] 0) (nhds (δ * (Real.pi ^ 2 / 6))) := by
    have hm0 : Tendsto (fun t : ℝ ↦ M₀ * t) (𝓝[>] 0) (nhds 0) := by simpa using hid.const_mul M₀
    simpa only [sub_zero] using (tendsto_sq_mul_boltzmannMean.const_mul δ).sub hm0
  have hstrict : c_lo < δ * (Real.pi ^ 2 / 6) := by
    dsimp only [c_lo, δ]; nlinarith [sq_pos_of_pos Real.pi_pos]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (hlim1.eventually (Ioi_mem_nhds hstrict)).and <|
      (hlim2.eventually (Ioi_mem_nhds hstrict)).and <|
        (tendsto_sq_mul_boltzmannMean.eventually (Iio_mem_nhds (lt_add_one _))).and <|
          tendsto_cube_mul_boltzmannVar.eventually (Iio_mem_nhds (lt_add_one _))
  let t_max : ℝ := min (1 / 2) (r / 2)
  have htmax1 : t_max ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (r / 2)]
  refine ⟨t_max, by positivity, htmax1, fun t ht0 ht_le ↦ ?_⟩
  obtain ⟨hb1, hb2, hb_m_ub, hb3⟩ := hr_sub ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    dsimp only [t_max] at ht_le; linarith [min_le_right (1 / 2) (r / 2)]), ht0⟩
  exact ⟨hb1.le.trans (hZ_pt t ht0 (ht_le.trans htmax1)), hb2.le.trans (hM_pt t ht0),
    (_root_.mul_le_mul_of_nonneg_left (restrictedBoltzmannMean_le_boltzmannMean A ht0)
      (sq_nonneg t)).trans hb_m_ub.le, hb3.le⟩

private lemma tendsto_threeQuarter_shift {B : ℝ} (hB : 0 ≤ B) (C : ℕ) :
    let w34 : ℕ → ℝ := fun N ↦ Real.sqrt N * Real.sqrt (Real.sqrt N)
    let shift : ℕ → ℕ := fun N ↦ ⌈B * w34 N⌉₊ + C
    let mOf : ℕ → ℕ := fun N ↦ N - shift N
    Tendsto (fun N : ℕ ↦ (shift N : ℝ) / (N : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ ↦ (mOf N : ℝ) / (N : ℝ)) atTop (nhds 1) ∧
      Tendsto (fun N : ℕ ↦ (mOf N : ℝ)) atTop atTop := by
  intro w34 shift mOf
  have hss_atTop : Tendsto (fun N : ℕ ↦ Real.sqrt (Real.sqrt N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hw34_div : Tendsto (fun N : ℕ ↦ w34 N / (N : ℝ)) atTop (nhds 0) := by
    refine (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hss_atTop).congr' <|
      (eventually_ge_atTop (1 : ℕ)).mono fun N hN1 ↦ ?_
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    let r : ℝ := Real.sqrt (Real.sqrt N)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
    have hr2 : r ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg N)
    have hr4 : r ^ 4 = (N : ℝ) := by
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2, Real.sq_sqrt hN_pos.le]
    have hw : w34 N = r ^ 3 := by change Real.sqrt N * r = r ^ 3; rw [← hr2]; ring
    change 1 / r = w34 N / (N : ℝ); rw [hw, ← hr4]; field_simp [hr_pos.ne']
  have hshift_div : Tendsto (fun N : ℕ ↦ (shift N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
    refine squeeze_zero' (g := fun N ↦ (B * w34 N + 1 + (C : ℝ)) / (N : ℝ))
      (Eventually.of_forall fun _ ↦ by positivity) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      dsimp only [shift]; push_cast
      linarith [(Nat.ceil_lt_add_one (by dsimp only [w34]; positivity : 0 ≤ B * w34 N)).le]
    · simpa only [mul_zero, add_zero] using ((hw34_div.const_mul B).add
        (tendsto_const_nhds (x := 1 + (C : ℝ)).div_atTop tendsto_natCast_atTop_atTop)).congr'
        (Eventually.of_forall fun _ ↦ by ring)
  have hm_div : Tendsto (fun N : ℕ ↦ (mOf N : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 - (shift N : ℝ) / (N : ℝ)) atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hshift_div
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hshift_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN1 hlt
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hsh_le : shift N ≤ N := Nat.cast_le (α := ℝ).mp (by linarith [(div_lt_iff₀ hN_pos).mp hlt])
    dsimp only [mOf]; rw [Nat.cast_sub hsh_le]; field_simp [hN_pos.ne']
  refine ⟨hshift_div, hm_div, tendsto_atTop_mono' atTop ?_
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hm_div.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN1 hgt
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hN1)).mp hgt).le

private lemma saddle_window_pointwise_bound {A : Set ℕ} {C_F N m : ℕ} {c_lo c_hi V₀ K_R t : ℝ}
    (hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi) (hV₀ : 0 < V₀)
    (hC_F : ∀ n ≥ C_F, 1 ≤ restrictedCount A n) (hN2 : 2 ≤ N)
    (hK_R : K_R = 2 * Real.sqrt (V₀ / (Real.sqrt c_lo) ^ 3)) (hm_le_N : m ≤ N)
    (hm_sum : m + (⌈(K_R + 1) * (Real.sqrt N * Real.sqrt (Real.sqrt N))⌉₊ + C_F) = N)
    (hm_half : (N : ℝ) / 2 ≤ (m : ℝ)) (ha_t : Real.sqrt (c_lo / (m : ℝ)) ≤ t)
    (ht_eq : restrictedBoltzmannMean A t = (m : ℝ))
    (hZ_t : c_lo ≤ t * Real.log (restrictedBoltzmannZ A t))
    (hm_ub_t : t ^ 2 * restrictedBoltzmannMean A t ≤ c_hi)
    (hvar_t : t ^ 3 * boltzmannVar t ≤ V₀) :
    2 * Real.sqrt c_lo * Real.sqrt ((m : ℝ) / (N : ℝ)) -
        Real.sqrt (2 * c_hi) * (K_R + 1) / Real.sqrt (Real.sqrt N) -
        (4 * Real.sqrt (Real.sqrt 3) / Real.sqrt (Real.sqrt N) + Real.log 2 / Real.sqrt N) ≤
      Real.log (restrictedCount A N : ℝ) / Real.sqrt N := by
  let w34 : ℕ → ℝ := fun n ↦ Real.sqrt n * Real.sqrt (Real.sqrt n)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hm_pos : 0 < (m : ℝ) := by linarith
  let a : ℝ := Real.sqrt (c_lo / (m : ℝ))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (_root_.div_pos hc_lo hm_pos)
  have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ha_t
  let M : ℕ := ⌈2 * Real.sqrt (boltzmannVar t)⌉₊
  obtain ⟨k, hk_Icc, hk_log⟩ := exists_mem_Icc_log_restrictedCount_ge A ht_pos ht_eq
  have hK_R_nn : 0 ≤ K_R := hK_R ▸ by positivity
  have hR_le : 2 * Real.sqrt (boltzmannVar t) ≤ K_R * w34 N := by
    have ht3_ge : a ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha_pos.le ha_t 3
    have hvar_nn : 0 ≤ boltzmannVar t := by
      rw [boltzmannVar_def]; exact tsum_nonneg fun _ ↦ by positivity
    have hvar_le_a : boltzmannVar t ≤ V₀ / a ^ 3 :=
      (le_div_iff₀ (pow_pos ha_pos 3)).mpr (by nlinarith)
    have ha3_eq : V₀ / a ^ 3 = (V₀ / (Real.sqrt c_lo) ^ 3) * (w34 m) ^ 2 := by
      have hs_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
      have hw_sq : (w34 m) ^ 2 = (Real.sqrt m) ^ 3 := by
        dsimp only [w34]; rw [mul_pow, Real.sq_sqrt hs_m_pos.le]; ring
      dsimp only [a]; rw [Real.sqrt_div hc_lo.le _, div_pow, hw_sq]
      field_simp [(Real.sqrt_pos.mpr hc_lo).ne', hs_m_pos.ne']
    have hw_mono : w34 m ≤ w34 N := mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm_le_N))
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm_le_N)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt_le := Real.sqrt_le_sqrt (hvar_le_a.trans_eq ha3_eq)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by dsimp only [w34]; positivity)] at hsqrt_le
    rw [hK_R]; linarith [_root_.mul_le_mul_of_nonneg_left hw_mono
      (by positivity : 0 ≤ 2 * Real.sqrt (V₀ / (Real.sqrt c_lo) ^ 3))]
  have hw34_ge1 : 1 ≤ w34 N := by
    have hs1 : (1 : ℝ) ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
    have hss1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt N) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
    dsimp only [w34]; nlinarith
  have hM_le_ceil : M ≤ ⌈(K_R + 1) * w34 N⌉₊ := Nat.ceil_mono (by linarith)
  have hM_real_le : (M : ℝ) ≤ (K_R + 1) * w34 N := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.sqrt (boltzmannVar t))]
  have hsum_w : m + (⌈(K_R + 1) * w34 N⌉₊ + C_F) = N := hm_sum
  have hk_hi : k ≤ m + M := (Finset.mem_Icc.mp hk_Icc).2
  have hk_le_N : k + C_F ≤ N := by omega
  have hlog_k_le_N : Real.log (restrictedCount A k : ℝ) ≤ Real.log (restrictedCount A N : ℝ) := by
    have hk_cnt : restrictedCount A k ≤ restrictedCount A N := by
      simpa only [Nat.add_sub_of_le (by omega : k ≤ N)] using
        restrictedCount_le_add_of_pos (hC_F (N - k) (by omega)) k
    rcases Nat.eq_zero_or_pos (restrictedCount A k) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact log_restrictedCount_nonneg A N
    · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hk_cnt)
  have hamgm : 2 * Real.sqrt c_lo * Real.sqrt m ≤
      t * (m : ℝ) + Real.log (restrictedBoltzmannZ A t) := by
    have hZ_div : c_lo / t ≤ Real.log (restrictedBoltzmannZ A t) :=
      (div_le_iff₀ ht_pos).mpr (by linarith)
    have hsq_nn : 0 ≤ (Real.sqrt (t * (m : ℝ)) - Real.sqrt (c_lo / t)) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc 2,
      ← Real.sqrt_mul (by positivity),
      show (t * (m : ℝ)) * (c_lo / t) = c_lo * (m : ℝ) by field_simp [ht_pos.ne'],
      Real.sqrt_mul hc_lo.le, ← mul_assoc] at hsq_nn
    linarith
  have ht_ub : t ≤ Real.sqrt (2 * c_hi) / Real.sqrt N := by
    rw [ht_eq] at hm_ub_t
    have hm_inv : c_hi / (m : ℝ) ≤ 2 * c_hi / (N : ℝ) :=
      (div_le_div_iff₀ hm_pos hN_pos).mpr
        (by linarith [_root_.mul_le_mul_of_nonneg_left hm_half hc_hi.le])
    have hsq_le := Real.sqrt_le_sqrt (((le_div_iff₀ hm_pos).mpr hm_ub_t).trans hm_inv)
    rwa [Real.sqrt_sq ht_pos.le, Real.sqrt_div (by positivity)] at hsq_le
  have hss_pos : 0 < Real.sqrt (Real.sqrt N) := Real.sqrt_pos.mpr hsN_pos
  have hss_sq : (Real.sqrt (Real.sqrt N)) ^ 2 = Real.sqrt N := Real.sq_sqrt hsN_pos.le
  have herr1 : t * (M : ℝ) / Real.sqrt N ≤
      Real.sqrt (2 * c_hi) * (K_R + 1) / Real.sqrt (Real.sqrt N) := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul ht_ub hM_real_le (Nat.cast_nonneg M) (by positivity)) hsN_pos.le).trans_eq ?_
    dsimp only [w34]; rw [← hss_sq]; field_simp [hss_pos.ne']; rw [Real.sqrt_sq hss_pos.le]
  have herr2 : (Real.log (2 * (M : ℝ) + 1) + Real.log 2) / Real.sqrt N ≤
      4 * Real.sqrt (Real.sqrt 3) / Real.sqrt (Real.sqrt N) + Real.log 2 / Real.sqrt N := by
    have hM_le_N : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
    have h1_le_N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hlog_le : Real.log (2 * (M : ℝ) + 1) ≤
        4 * Real.sqrt (Real.sqrt 3) * Real.sqrt (Real.sqrt N) :=
      (Real.log_le_log (by positivity) (by linarith : 2 * (M : ℝ) + 1 ≤ 3 * (N : ℝ))).trans <|
        (log_le_four_mul_sqrt_sqrt (by positivity)).trans_eq <| by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity)]; ring
    rw [add_div]; refine _root_.add_le_add ((div_le_div_of_nonneg_right hlog_le
      hsN_pos.le).trans_eq ?_) le_rfl
    rw [← hss_sq]; field_simp [hss_pos.ne']; rw [Real.sqrt_sq hss_pos.le]
  have hdiv_N := div_le_div_of_nonneg_right (by linarith :
    2 * Real.sqrt c_lo * Real.sqrt m - t * (M : ℝ) -
      (Real.log (2 * (M : ℝ) + 1) + Real.log 2) ≤ Real.log (restrictedCount A N : ℝ)) hsN_pos.le
  rw [sub_div, sub_div, show 2 * Real.sqrt c_lo * Real.sqrt m / Real.sqrt N =
    2 * Real.sqrt c_lo * Real.sqrt ((m : ℝ) / (N : ℝ)) by
      rw [Real.sqrt_div hm_pos.le, mul_div_assoc]] at hdiv_N
  linarith

private lemma le_liminf_log_restrictedCount_div_sqrt_sub_eps {A : Set ℕ}
    (hA : Nat.setGcd A = 1) {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : 2 * ε < lowerAsymptoticDensity A) :
    Real.pi * Real.sqrt (2 * (lowerAsymptoticDensity A - 2 * ε) / 3) ≤
      liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) atTop := by
  let α := lowerAsymptoticDensity A
  let c_lo : ℝ := (α - 2 * ε) * Real.pi ^ 2 / 6
  let c_hi : ℝ := Real.pi ^ 2 / 6 + 1
  let V₀ : ℝ := Real.pi ^ 2 / 3 + 1
  have hc_lo : 0 < c_lo := by dsimp only [c_lo, α]; positivity
  obtain ⟨C_F, hC_F⟩ := exists_forall_ge_one_le_restrictedCount hA
  obtain ⟨t_max, ht_max_pos, _, ht_bounds⟩ := exists_small_t_restrictedBoltzmann_bounds hε_pos hε_lt
  let K_R : ℝ := 2 * Real.sqrt (V₀ / (Real.sqrt c_lo) ^ 3)
  let w34 : ℕ → ℝ := fun N ↦ Real.sqrt N * Real.sqrt (Real.sqrt N)
  let shift : ℕ → ℕ := fun N ↦ ⌈(K_R + 1) * w34 N⌉₊ + C_F
  let mOf : ℕ → ℕ := fun N ↦ N - shift N
  obtain ⟨hshift_div, hm_div, hm_atTop⟩ :=
    tendsto_threeQuarter_shift (B := K_R + 1) (by positivity) C_F
  have hs_atTop : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hss_atTop : Tendsto (fun N : ℕ ↦ Real.sqrt (Real.sqrt N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hs_atTop
  let K_main : ℝ := Real.pi * Real.sqrt (2 * (α - 2 * ε) / 3)
  let err1 : ℕ → ℝ := fun N ↦ Real.sqrt (2 * c_hi) * (K_R + 1) / Real.sqrt (Real.sqrt N)
  let err2 : ℕ → ℝ := fun N ↦
    4 * Real.sqrt (Real.sqrt 3) / Real.sqrt (Real.sqrt N) + Real.log 2 / Real.sqrt N
  let lhs : ℕ → ℝ := fun N ↦ K_main * Real.sqrt ((mOf N : ℝ) / (N : ℝ)) - err1 N - err2 N
  have hlhs_lim : Tendsto lhs atTop (nhds K_main) := by
    have hsq_m : Tendsto (fun N : ℕ ↦ Real.sqrt ((mOf N : ℝ) / (N : ℝ))) atTop (nhds 1) := by
      have h0 := Real.continuous_sqrt.continuousAt (x := (1 : ℝ)).tendsto.comp hm_div
      rwa [Real.sqrt_one] at h0
    have he1 : Tendsto err1 atTop (nhds 0) := tendsto_const_nhds.div_atTop hss_atTop
    have he2 : Tendsto err2 atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 4 * Real.sqrt (Real.sqrt 3)).div_atTop hss_atTop).add
        (tendsto_const_nhds (x := Real.log 2).div_atTop hs_atTop)
    have htot := ((hsq_m.const_mul K_main).sub he1).sub he2
    rwa [mul_one, sub_zero, sub_zero] at htot
  have hev_ge : ∀ᶠ N : ℕ in atTop, lhs N ≤ Real.log (restrictedCount A N : ℝ) / Real.sqrt N := by
    have hev_m_half : ∀ᶠ N : ℕ in atTop, (N : ℝ) / 2 ≤ (mOf N : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        hm_div.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN1 hgt
      linarith [(lt_div_iff₀ (Nat.cast_pos.mpr hN1)).mp hgt]
    filter_upwards [eventually_ge_atTop (2 : ℕ),
      hshift_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hev_m_half,
      hm_atTop.eventually (eventually_ge_atTop (restrictedBoltzmannMean A t_max)),
      hm_atTop.eventually (eventually_ge_atTop (c_lo / t_max ^ 2))]
      with N hN2 hsh_lt hm_half hm_mean ha_le
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hm_pos : 0 < (mOf N : ℝ) := by linarith
    have hsh_le_N : shift N ≤ N :=
      Nat.cast_le (α := ℝ).mp (by linarith [(div_lt_iff₀ hN_pos).mp hsh_lt])
    let a : ℝ := Real.sqrt (c_lo / (mOf N : ℝ))
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (_root_.div_pos hc_lo hm_pos)
    have ha_tmax : a ≤ t_max := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos ht_max_pos)).mp ha_le
      rw [← Real.sqrt_sq ht_max_pos.le]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ hm_pos).mpr (by nlinarith))
    have hmean_a : (mOf N : ℝ) ≤ restrictedBoltzmannMean A a := by
      have hba : c_lo ≤ a ^ 2 * restrictedBoltzmannMean A a := (ht_bounds a ha_pos ha_tmax).2.1
      rw [show a ^ 2 = c_lo / (mOf N : ℝ) from Real.sq_sqrt (by positivity),
        div_mul_eq_mul_div, le_div_iff₀ hm_pos] at hba
      exact le_of_mul_le_mul_left hba hc_lo
    obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' ha_tmax
      ((continuousOn_restrictedBoltzmannMean A).mono fun _ hx ↦
        Set.mem_Ioi.mpr (lt_of_lt_of_le ha_pos hx.1)) ⟨hm_mean, hmean_a⟩
    obtain ⟨hZ_t, _, hm_ub_t, hvar_t⟩ := ht_bounds t (lt_of_lt_of_le ha_pos ht_mem.1) ht_mem.2
    have hpt := saddle_window_pointwise_bound hc_lo (by positivity) (by positivity) hC_F hN2 rfl
      (Nat.sub_le N _) (Nat.sub_add_cancel hsh_le_N) hm_half ht_mem.1 ht_eq hZ_t hm_ub_t hvar_t
    rwa [show 2 * Real.sqrt c_lo = K_main from two_mul_sqrt_pi_sq_div_six _] at hpt
  exact hlhs_lim.liminf_eq.symm.trans_le <| liminf_le_liminf hev_ge hlhs_lim.isBoundedUnder_ge
    (isCoboundedUnder_ge_log_restrictedCount_div_sqrt A)

/-- For every subset $A \subseteq \mathbb{N}$ with $\gcd(A) = 1$ and lower asymptotic natural
density $\alpha = \underline{d}(A)$,
$$\pi \sqrt{\frac{2 \alpha}{3}} \le \liminf_{n \to \infty} \frac{\log p_A(n)}{\sqrt{n}}.$$ -/
theorem le_liminf_log_restrictedCount_div_sqrt {A : Set ℕ} (hA : Nat.setGcd A = 1) :
    Real.pi * Real.sqrt (2 * lowerAsymptoticDensity A / 3) ≤
      liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) atTop := by
  let α := lowerAsymptoticDensity A
  rcases eq_or_lt_of_le (lowerAsymptoticDensity_nonneg A) with h0 | hα_pos
  · rw [← h0, mul_zero, zero_div, Real.sqrt_zero, mul_zero]
    exact le_liminf_of_le (isCoboundedUnder_ge_log_restrictedCount_div_sqrt A)
      (Eventually.of_forall (log_restrictedCount_div_sqrt_nonneg A))
  · have hsub : Tendsto (fun j : ℕ ↦ α / (4 * ((j : ℝ) + 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop <| Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hinner : Tendsto (fun j : ℕ ↦ 2 * (α - 2 * (α / (4 * ((j : ℝ) + 1)))) / 3)
        atTop (nhds (2 * α / 3)) := by
      simpa only [mul_zero, sub_zero] using
        ((tendsto_const_nhds.sub (hsub.const_mul 2)).const_mul 2).div_const 3
    refine le_of_tendsto ((Real.continuous_sqrt.continuousAt.tendsto.comp hinner).const_mul Real.pi)
      (Eventually.of_forall fun j ↦ ?_)
    let ε : ℝ := α / (4 * ((j : ℝ) + 1))
    have hε_lt : 2 * ε < α := by
      dsimp only [ε]; rw [mul_div_assoc']
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
    exact le_liminf_log_restrictedCount_div_sqrt_sub_eps hA (_root_.div_pos hα_pos (by positivity))
      hε_lt

/-- For every subset $A \subseteq \mathbb{N}$ with $\gcd(A) = 1$ and positive lower asymptotic
natural density $\alpha = \underline{d}(A) > 0$,
$$1 \le \liminf_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \alpha n \rfloor)}.$$ -/
theorem one_le_liminf_log_restrictedCount_div_log_partition {A : Set ℕ}
    (hA : Nat.setGcd A = 1) (hα : 0 < lowerAsymptoticDensity A) :
    1 ≤ liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
      Real.log (Fintype.card (Nat.Partition ⌊lowerAsymptoticDensity A * (n : ℝ)⌋₊) : ℝ)) atTop := by
  let α := lowerAsymptoticDensity A
  have hbound : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ≤ liminf (fun n : ℕ ↦
      Real.log (restrictedCount A n : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) atTop := fun k ↦ by
    let c₀ : ℝ := Real.pi / Real.sqrt 6
    have hc₀_pos : 0 < c₀ := _root_.div_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
    let K : ℝ := c₀ * (1 - 1 / ((k : ℝ) + 2))
    have hlt_lim : 2 * K * Real.sqrt α <
        liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) atTop := by
      have heq_main : 2 * c₀ * Real.sqrt α = Real.pi * Real.sqrt (2 * α / 3) := by
        dsimp only [c₀]
        rw [two_mul_pi_div_sqrt_six, mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
          show (2 / 3 : ℝ) * α = 2 * α / 3 by ring]
      have : 0 < 2 * c₀ * (1 / ((k : ℝ) + 2)) * Real.sqrt α :=
        mul_pos (mul_pos (by positivity) (_root_.div_pos zero_lt_one (by positivity)))
          (Real.sqrt_pos.mpr hα)
      exact (by dsimp only [K]; linarith : 2 * K * Real.sqrt α < 2 * c₀ * Real.sqrt α).trans_le
        (heq_main.trans_le (le_liminf_log_restrictedCount_div_sqrt hA))
    have hev := eventually_lt_of_lt_liminf hlt_lim
      (isBoundedUnder_ge_log_restrictedCount_div_sqrt A)
    have hg_ge : ∀ᶠ n : ℕ in atTop,
        (2 * K - 0) * Real.sqrt (α * (n : ℝ)) ≤ Real.log (restrictedCount A n : ℝ) := by
      filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
      have h1 := ((lt_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))).mp hn).le
      rwa [sub_zero, Real.sqrt_mul hα.le, ← mul_assoc]
    refine le_trans (le_of_eq ?_) (le_liminf_div_log_card_partition_floor hα
      (Eventually.of_forall (log_restrictedCount_le_log_partition A)) tendsto_const_nhds hg_ge)
    dsimp only [K, c₀]
    field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
  have hlim : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub <|
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

/-- Nathanson's asymptotic inequalities: for every subset $A \subseteq \mathbb{N}$ with
$\gcd(A) = 1$ and positive lower asymptotic natural density $\alpha = \underline{d}(A) > 0$
(hence also positive upper natural density $\beta = \overline{d}(A) \ge \alpha > 0$),
$$1 \le \liminf_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \alpha n \rfloor)}
  \quad \text{and} \quad
  \limsup_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \beta n \rfloor)} \le 1.$$ -/
theorem nathanson_liminf_and_limsup_bounds {A : Set ℕ}
    (hA : Nat.setGcd A = 1) (hα : 0 < lowerAsymptoticDensity A) :
    1 ≤ liminf (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊lowerAsymptoticDensity A * (n : ℝ)⌋₊) : ℝ)) atTop ∧
    limsup (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊upperNaturalDensity A * (n : ℝ)⌋₊) : ℝ)) atTop ≤ 1 :=
  ⟨one_le_liminf_log_restrictedCount_div_log_partition hA hα,
   limsup_log_restrictedCount_div_log_partition_le_one
     (hα.trans_le (lowerAsymptoticDensity_le_upperNaturalDensity A))⟩

/-- Erdős's $\sqrt{n}$-normalized limit theorem (valid for all $\alpha \in [0, 1]$, including
$\alpha = 0$): if $\gcd(A) = 1$ and $A$ has asymptotic natural density $\alpha$, then
$$\lim_{n \to \infty} \frac{\log p_A(n)}{\sqrt{n}} = \pi \sqrt{\frac{2 \alpha}{3}}.$$ -/
theorem erdos_tendsto_log_restrictedCount_div_sqrt {A : Set ℕ} {α : ℝ}
    (hA : Nat.setGcd A = 1) (hd : HasAsymptoticDensity A α) :
    Tendsto (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n)
      atTop (nhds (Real.pi * Real.sqrt (2 * α / 3))) := by
  have hlo := le_liminf_log_restrictedCount_div_sqrt hA; rw [hd.lowerAsymptoticDensity_eq] at hlo
  have hhi := limsup_log_restrictedCount_div_sqrt_le A; rw [hd.upperNaturalDensity_eq] at hhi
  exact tendsto_of_le_liminf_of_limsup_le hlo hhi
    (isBoundedUnder_le_log_restrictedCount_div_sqrt A)
    (isBoundedUnder_ge_log_restrictedCount_div_sqrt A)

/-- Erdős's direct limit theorem: for every subset $A \subseteq \mathbb{N}$ with $\gcd(A) = 1$
and positive asymptotic natural density $\alpha > 0$,
$$\lim_{n \to \infty} \frac{\log p_A(n)}{\log p(\lfloor \alpha n \rfloor)} = 1
  \quad \text{and} \quad
  \lim_{n \to \infty} \frac{\log p_A(n)}{\pi \sqrt{2 \alpha n / 3}} = 1.$$ -/
theorem erdos_tendsto_log_restrictedCount_div_log_partition {A : Set ℕ} {α : ℝ}
    (hA : Nat.setGcd A = 1) (hd : HasAsymptoticDensity A α) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ ↦
        Real.log (restrictedCount A n : ℝ) / (Real.pi * Real.sqrt (2 * α * (n : ℝ) / 3)))
        atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
      Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) atTop (nhds 1) := by
    have hlo := one_le_liminf_log_restrictedCount_div_log_partition hA
      (hd.lowerAsymptoticDensity_eq.symm ▸ hα)
    have hhi := limsup_log_restrictedCount_div_log_partition_le_one
      (hd.upperNaturalDensity_eq.symm ▸ hα)
    rw [hd.lowerAsymptoticDensity_eq] at hlo; rw [hd.upperNaturalDensity_eq] at hhi
    exact tendsto_of_le_liminf_of_limsup_le hlo hhi
      (isBoundedUnder_le_log_restrictedCount_div_floor A hα)
      (isBoundedUnder_ge_log_restrictedCount_div_floor A hα)
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.log (restrictedCount A n : ℝ) /
          Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ)) *
        (Real.log (Fintype.card (Nat.Partition ⌊α * (n : ℝ)⌋₊) : ℝ) /
          (Real.pi * Real.sqrt (2 * α * (n : ℝ) / 3)))) atTop (nhds 1) := by
    simpa only [mul_one] using h1.mul (tendsto_log_card_partition_floor_mul_div hα)
  refine ⟨h1, hprod.congr' ?_⟩
  filter_upwards [((tendsto_natCast_atTop_atTop.const_mul_atTop hα).eventually
    (eventually_ge_atTop (2 : ℝ))).mono fun _ hn ↦ Nat.le_floor hn] with n hn
  have hlog_ne := (log_card_partition_pos hn).ne'; field_simp [hlog_ne]

end LowerDensityAndMainTheorems

/-! ### 3. Non-Vacuity Witness -/

section NonVacuityWitness

/-- Non-vacuity witness for Erdős's and Nathanson's limit theorems on the proper nontrivial
subset $A = \{k \in \mathbb{N} \mid k \text{ odd}\}$ of asymptotic natural density $1 / 2$. -/
theorem nathanson_nonvacuity_witness :
    let A : Set ℕ := {k : ℕ | Odd k}
    Nontrivial A ∧ A ≠ Set.univ ∧ Nat.setGcd A = 1 ∧ HasAsymptoticDensity A (1 / 2) ∧
      Tendsto (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
        Real.log (Fintype.card (Nat.Partition ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊) : ℝ)) atTop (nhds 1) := by
  intro A
  have hnt : Nontrivial A := ⟨⟨1, by decide⟩, ⟨3, by decide⟩, fun h ↦ by cases h⟩
  have hne_univ : A ≠ Set.univ := fun h ↦
    absurd (h ▸ Set.mem_univ 2 : (2 : ℕ) ∈ A) (by decide : ¬ Odd 2)
  have hgcd : Nat.setGcd A = 1 := setGcd_eq_one_of_one_mem (by decide : Odd 1)
  have hd : HasAsymptoticDensity A (1 / 2) := by
    rw [show A = {n : ℕ | Even n}ᶜ by ext k; simp [A, Nat.not_even_iff_odd],
      show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
    exact hasAsymptoticDensity_even.compl
  exact ⟨hnt, hne_univ, hgcd, hd,
    (erdos_tendsto_log_restrictedCount_div_log_partition hgcd hd (by norm_num)).1⟩

end NonVacuityWitness

end Papers.arxiv_2104_02692
