module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Fryganiotis, Symeon Papavassiliou,
   Christos Pelekis, "A note on the network coloring game: A randomized distributed $(\Delta
   +1)$-coloring algorithm", arXiv:2106.00402, https://arxiv.org/abs/2106.00402. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2106_00402.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Step and Two-Step Transition Bounds (Lemmas 1 and 2)

This module proves the elementary product-PMF and arithmetic-geometric mean tools together with
the Frugal one-step available-color bound (Lemma 1, ``) and two-step happiness
lower bound (Lemma 2, ``) of Fryganiotis, Papavassiliou, and Pelekis
(`arXiv:2106.00402`, Section 2).

## Main results

- `one_sub_inv_pow_ge_quarter` and `one_sub_inv_pow_sub_one_ge_inv_exp` — elementary bounds
  `(1 - 1 / m)^m ≥ 1 / 4` and `(1 - 1 / m)^(m - 1) ≥ e⁻¹` for `m ≥ 2`.
- `pmf_pi_prob_forall_ne`, `pmf_pi_prob_forall_ne_self`, `pmf_pi_prob_isHappy`,
  `pmf_bind_toMeasure_real`, `two_step_unhappy_contraction_of_kernel` — reusable finite product
  PMF and two-step Markov chain contraction tools.
- `frugal_first_round_freeColors`, `frugal_first_round_candidateColors`,
  `frugal_first_round_disjunctive` — sharp repairs of Lemma 1 (``).
- `frugal_second_round_conditional_lower`, `frugal_second_round_given_good`,
  `frugal_two_step_happy_prob_ge`, `frugal_two_step_unhappy_contraction`, and
  `frugal_second_round` — Lemma 2 (``).
-/

public section

namespace Papers.arxiv_2106_00402

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

section ElementaryInequalities

/-- For every integer `m ≥ 2`, `(1 - 1 / m) ^ m ≥ 1 / 4`. -/
theorem one_sub_inv_pow_ge_quarter {m : ℕ} (hm : 2 ≤ m) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num
  | succ n hn ih =>
    refine ih.trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hns_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hdenom_pos : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
    have hbase_pos : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
      rw [sub_pos, div_lt_one hn_pos]
      linarith
    have hx_nonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ 2 - 1) := by positivity
    have hbern : 1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) ≤
        (1 + 1 / ((n : ℝ) ^ 2 - 1)) ^ n :=
      one_add_mul_le_pow (by linarith) n
    have hratio : 1 + 1 / ((n : ℝ) ^ 2 - 1) =
        (1 - 1 / ((n : ℝ) + 1)) / (1 - 1 / (n : ℝ)) := by
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hn_pos.ne', hns_pos.ne', hdenom_pos.ne', hbase_pos.ne', hn1_ne]
      ring
    have hmul : (1 : ℝ) ≤
        (1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) * ((n : ℝ) / ((n : ℝ) + 1)) := by
      have h1 : (1 + (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1))) * ((n : ℝ) / ((n : ℝ) + 1)) - 1 =
          1 / (((n : ℝ) ^ 2 - 1) * ((n : ℝ) + 1)) := by
        field_simp [hdenom_pos.ne', hns_pos.ne']
        ring
      have hpos : (0 : ℝ) ≤ 1 / (((n : ℝ) ^ 2 - 1) * ((n : ℝ) + 1)) := by positivity
      linarith
    have hstep : (1 : ℝ) ≤
        ((1 - 1 / ((n : ℝ) + 1)) / (1 - 1 / (n : ℝ))) ^ n * (1 - 1 / ((n : ℝ) + 1)) := by
      have hrewrite : (1 - 1 / ((n : ℝ) + 1)) = (n : ℝ) / ((n : ℝ) + 1) := by
        field_simp [hns_pos.ne']
        ring
      rw [← hratio, hrewrite]
      exact hmul.trans (mul_le_mul_of_nonneg_right hbern (by positivity))
    have hpow_pos : (0 : ℝ) < (1 - 1 / (n : ℝ)) ^ n := pow_pos hbase_pos n
    have hfin := mul_le_mul_of_nonneg_right hstep hpow_pos.le
    rw [one_mul, div_pow] at hfin
    have hsimp :
        (1 - 1 / ((n : ℝ) + 1)) ^ n / (1 - 1 / (n : ℝ)) ^ n * (1 - 1 / ((n : ℝ) + 1)) *
          (1 - 1 / (n : ℝ)) ^ n = (1 - 1 / ((n : ℝ) + 1)) ^ (n + 1) := by
      rw [pow_succ, mul_right_comm, div_mul_cancel₀ _ hpow_pos.ne']
    rw [hsimp] at hfin
    simpa [Nat.cast_add, Nat.cast_one] using hfin

/-- For every integer `m ≥ 2`, `(1 - 1 / m) ^ (m - 1) ≥ e⁻¹`. -/
theorem one_sub_inv_pow_sub_one_ge_inv_exp {m : ℕ} (hm : 2 ≤ m) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / (m : ℝ)) ^ (m - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbase_pos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [sub_pos, div_lt_one hm_pos]
    linarith
  have hinv_eq : (1 - 1 / (m : ℝ))⁻¹ = 1 + 1 / ((m - 1 : ℕ) : ℝ) := by
    rw [hm_cast]
    have hne : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hm_pos.ne', hne]
    ring
  have hexp_step : (1 - 1 / (m : ℝ))⁻¹ ≤ Real.exp (1 / ((m - 1 : ℕ) : ℝ)) := by
    rw [hinv_eq, add_comm]
    exact Real.add_one_le_exp _
  have hpow : ((1 - 1 / (m : ℝ))⁻¹) ^ (m - 1) ≤ Real.exp 1 := by
    calc
      ((1 - 1 / (m : ℝ))⁻¹) ^ (m - 1)
        ≤ (Real.exp (1 / ((m - 1 : ℕ) : ℝ))) ^ (m - 1) :=
          pow_le_pow_left₀ (by positivity) hexp_step (m - 1)
      _ = Real.exp (((m - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          rw [mul_one_div_cancel hm1_pos.ne']
  rw [inv_pow] at hpow
  have hpow_pos : (0 : ℝ) < (1 - 1 / (m : ℝ)) ^ (m - 1) := pow_pos hbase_pos _
  exact (inv_le_comm₀ hpow_pos (Real.exp_pos 1)).mp hpow

/-- Uniform AM-GM inequality on a nonempty `Finset`. -/
theorem geom_mean_le_arith_mean_uniform {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ ((s.card : ℝ)⁻¹) ≤ (∑ i ∈ s, f i) / (s.card : ℝ) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have h := Real.geom_mean_le_arith_mean s (fun _ ↦ (1 : ℝ)) f
    (fun _ _ ↦ zero_le_one) (by simpa using hcard) hf
  simpa only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using h

/-- Nonnegativity of `1 - 1 / m` for `m ≥ 2`. -/
theorem one_sub_inv_nonneg_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    (0 : ℝ) ≤ 1 - 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [sub_nonneg, div_le_one hm_pos]
  linarith

/-- Upper bound `1 - 1 / m ≤ 1`. -/
theorem one_sub_inv_le_one {m : ℕ} :
    1 - 1 / (m : ℝ) ≤ (1 : ℝ) := by
  have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  linarith

/-- Product of an indicator `if i ∈ A then p else 1` over `R` is bounded below by `p ^ m`
whenever `|R ∩ A| ≤ m` and `0 ≤ p ≤ 1`. -/
theorem prod_indicator_ge_pow {k : ℕ} (R A : Finset (Fin k)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ} (hm : (R.filter (· ∈ A)).card ≤ m) :
    p ^ m ≤ ∏ i ∈ R, if i ∈ A then p else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  exact pow_le_pow_of_le_one hp0 hp1 hm

end ElementaryInequalities

section ProductPMFLemmas

/-- Real probability of a set under a `PMF` on a finite type equals the finite sum of masses. -/
theorem pmf_toMeasure_real_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    p.toMeasure.real s = ∑ x : α, if x ∈ s then (p x).toReal else 0 := by
  rw [Measure.real, PMF.toMeasure_apply_fintype p s]
  rw [ENNReal.toReal_sum (fun x _ ↦ by
    rw [Set.indicator_apply]
    split_ifs
    · exact p.apply_ne_top x
    · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Set.indicator_apply]
  split_ifs <;> simp

/-- Sum of real point masses of a `PMF` on a finite type equals `1`. -/
theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  have htsum : ∑ x : α, p x = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have h := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x), ENNReal.toReal_one] at h
  exact h

/-- Sum of real point masses excluding a single point equals `1 - (p a).toReal`. -/
theorem pmf_sum_erase_toReal {α : Type*} [Fintype α] [DecidableEq α] (p : PMF α) (a : α) :
    ∑ x ∈ Finset.univ.erase a, (p x).toReal = 1 - (p a).toReal := by
  have h := Finset.add_sum_erase (s := (Finset.univ : Finset α)) (f := fun x ↦ (p x).toReal)
    (Finset.mem_univ a)
  rw [pmf_sum_toReal_eq_one p] at h
  linarith

/-- Product of `toReal` values of a product PMF `Cslib.Probability.PMF.pi`. -/
private theorem pmf_pi_toReal_apply {V : Type*} [Fintype V] {k : ℕ}
    (p : V → PMF (Fin k)) (c : V → Fin k) :
    (Cslib.Probability.PMF.pi p c).toReal = ∏ v : V, (p v (c v)).toReal := by
  rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

/-- Helper identity factoring a restricted sum of products over `V → Fin k`. -/
private theorem sum_pi_indicator_prod {V : Type*} [Fintype V] {k : ℕ}
    (p : V → PMF (Fin k)) (T : V → Finset (Fin k)) :
    let _ := Classical.decEq V
    ∑ c' : V → Fin k, (if ∀ u : V, c' u ∈ T u then ∏ u : V, (p u (c' u)).toReal else 0) =
      ∏ u : V, ∑ a ∈ T u, (p u a).toReal := by
  classical
  have hpoint (c' : V → Fin k) :
      (if ∀ u : V, c' u ∈ T u then ∏ u : V, (p u (c' u)).toReal else 0) =
        ∏ u : V, if c' u ∈ T u then (p u (c' u)).toReal else 0 := by
    by_cases h : ∀ u : V, c' u ∈ T u
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun u _ ↦ (ite_eq_left (h u)).symm
    · rw [ite_eq_right h]
      push Not at h
      rcases h with ⟨u, hu⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)
  simp_rw [hpoint]
  rw [← Fintype.prod_sum (fun u a ↦ if a ∈ T u then (p u a).toReal else 0)]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Under an independent product PMF `pi p`, the probability that no vertex in `S` chooses
color `i` equals `∏ u ∈ S, (1 - (p u i).toReal)`. -/
theorem pmf_pi_prob_forall_ne {V : Type*} [Fintype V] {k : ℕ}
    (p : V → PMF (Fin k)) (S : Finset V) (i : Fin k) :
    (Cslib.Probability.PMF.pi p).toMeasure.real {c' : V → Fin k | ∀ u ∈ S, c' u ≠ i} =
      ∏ u ∈ S, (1 - (p u i).toReal) := by
  classical
  rw [pmf_toMeasure_real_eq_sum]
  let T : V → Finset (Fin k) := fun u ↦ if u ∈ S then Finset.univ.erase i else Finset.univ
  have hsum : (∑ c' : V → Fin k,
      if c' ∈ ({c' : V → Fin k | ∀ u ∈ S, c' u ≠ i} : Set (V → Fin k))
      then (Cslib.Probability.PMF.pi p c').toReal else 0) =
      ∑ c' : V → Fin k, if ∀ u : V, c' u ∈ T u then ∏ u : V, (p u (c' u)).toReal else 0 := by
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hiff : (c' ∈ ({c' : V → Fin k | ∀ u ∈ S, c' u ≠ i} : Set (V → Fin k))) ↔
        ∀ u : V, c' u ∈ T u := by
      simp only [Set.mem_ofPred_eq, T]
      constructor
      · intro h u
        split_ifs with hu
        · exact Finset.mem_erase.mpr ⟨h u hu, Finset.mem_univ _⟩
        · exact Finset.mem_univ _
      · intro h u hu
        have h' := h u
        rw [ite_eq_left hu, Finset.mem_erase] at h'
        exact h'.1
    by_cases hc' : ∀ u : V, c' u ∈ T u
    · rw [ite_eq_left (hiff.mpr hc'), ite_eq_left hc', pmf_pi_toReal_apply]
    · rw [ite_eq_right (fun h ↦ hc' (hiff.mp h)), ite_eq_right hc']
  rw [hsum, sum_pi_indicator_prod]
  have hprod : ∏ u : V, ∑ a ∈ T u, (p u a).toReal =
      ∏ u : V, if u ∈ S then (1 - (p u i).toReal) else 1 := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    dsimp only [T]
    split_ifs with hu
    · exact pmf_sum_erase_toReal (p u) i
    · exact pmf_sum_toReal_eq_one (p u)
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- Under an independent product PMF `pi p`, for any vertex `v` and any set `S` not containing `v`,
the probability that `c' v` differs from `c' u` for all `u ∈ S` equals
`∑ i, (p v i).toReal * ∏ u ∈ S, (1 - (p u i).toReal)`. -/
theorem pmf_pi_prob_forall_ne_self {V : Type*} [Fintype V] {k : ℕ}
    (p : V → PMF (Fin k)) (v : V) (S : Finset V) (hv : v ∉ S) :
    (Cslib.Probability.PMF.pi p).toMeasure.real {c' : V → Fin k | ∀ u ∈ S, c' u ≠ c' v} =
      ∑ i : Fin k, (p v i).toReal * ∏ u ∈ S, (1 - (p u i).toReal) := by
  classical
  rw [pmf_toMeasure_real_eq_sum]
  have hpart : (∑ c' : V → Fin k,
      if c' ∈ ({c' : V → Fin k | ∀ u ∈ S, c' u ≠ c' v} : Set (V → Fin k))
      then (Cslib.Probability.PMF.pi p c').toReal else 0) =
      ∑ i : Fin k, ∑ c' : V → Fin k,
        if c' v = i ∧ ∀ u ∈ S, c' u ≠ i then (Cslib.Probability.PMF.pi p c').toReal else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    by_cases h : ∀ u ∈ S, c' u ≠ c' v
    · rw [ite_eq_left h, Finset.sum_eq_single (c' v)]
      · rw [ite_eq_left ⟨rfl, h⟩]
      · intro i _ hne
        exact ite_eq_right fun hc ↦ hne hc.1.symm
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
      rintro ⟨rfl, hi⟩
      exact h hi
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let T : V → Finset (Fin k) :=
    fun u ↦ if u = v then {i} else if u ∈ S then Finset.univ.erase i else Finset.univ
  have hsum : (∑ c' : V → Fin k,
      if c' v = i ∧ ∀ u ∈ S, c' u ≠ i then (Cslib.Probability.PMF.pi p c').toReal else 0) =
      ∑ c' : V → Fin k, if ∀ u : V, c' u ∈ T u then ∏ u : V, (p u (c' u)).toReal else 0 := by
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hiff : (c' v = i ∧ ∀ u ∈ S, c' u ≠ i) ↔ ∀ u : V, c' u ∈ T u := by
      dsimp only [T]
      constructor
      · rintro ⟨hcv, hS⟩ u
        split_ifs with huv huS
        · subst huv; exact Finset.mem_singleton.mpr hcv
        · exact Finset.mem_erase.mpr ⟨hS u huS, Finset.mem_univ _⟩
        · exact Finset.mem_univ _
      · intro h
        refine ⟨?_, ?_⟩
        · have h' := h v
          rw [ite_eq_left rfl, Finset.mem_singleton] at h'
          exact h'
        · intro u huS
          have huv : u ≠ v := fun heq ↦ hv (heq ▸ huS)
          have h' := h u
          rw [ite_eq_right huv, ite_eq_left huS, Finset.mem_erase] at h'
          exact h'.1
    by_cases hc' : ∀ u : V, c' u ∈ T u
    · rw [ite_eq_left (hiff.mpr hc'), ite_eq_left hc', pmf_pi_toReal_apply]
    · rw [ite_eq_right (fun h ↦ hc' (hiff.mp h)), ite_eq_right hc']
  rw [hsum, sum_pi_indicator_prod]
  have hterm (u : V) : ∑ a ∈ T u, (p u a).toReal =
      if u = v then (p v i).toReal else if u ∈ S then (1 - (p u i).toReal) else 1 := by
    dsimp only [T]
    split_ifs with huv huS
    · subst huv; simp
    · exact pmf_sum_erase_toReal (p u) i
    · exact pmf_sum_toReal_eq_one (p u)
  rw [Finset.prod_congr rfl fun u _ ↦ hterm u]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), ite_eq_left rfl]
  congr 1
  have herase : ∏ u ∈ Finset.univ.erase v,
      (if u = v then (p v i).toReal else if u ∈ S then 1 - (p u i).toReal else 1) =
      ∏ u ∈ Finset.univ.erase v, (if u ∈ S then 1 - (p u i).toReal else 1) := by
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hu).1]
  rw [herase, Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext u
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hv (heq ▸ h), h⟩⟩

/-- General happiness probability under any independent product PMF `pi p`. -/
theorem pmf_pi_prob_isHappy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (p : V → PMF (Fin k)) (v : V) :
    (Cslib.Probability.PMF.pi p).toMeasure.real {c' : V → Fin k | isHappy G c' v} =
      ∑ i : Fin k, (p v i).toReal * ∏ u ∈ G.neighborFinset v, (1 - (p u i).toReal) := by
  have hset : {c' : V → Fin k | isHappy G c' v} =
      {c' : V → Fin k | ∀ u ∈ G.neighborFinset v, c' u ≠ c' v} := by
    ext c'
    exact isHappy_iff_neighborFinset G c' v
  have hv : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  rw [hset]
  exact pmf_pi_prob_forall_ne_self p v (G.neighborFinset v) hv

/-- Markov's inequality on a finite `PMF` for a function nonnegative on the support. -/
theorem pmf_markov_gt {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (p : PMF α) (X : α → ℝ) (hX : ∀ x ∈ p.support, 0 ≤ X x) {a : ℝ} :
    a * p.toMeasure.real {x | a < X x} ≤ ∑ x : α, (p x).toReal * X x := by
  classical
  rw [pmf_toMeasure_real_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  simp only [Set.mem_ofPred_eq]
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hmem : x ∈ p.support := (PMF.mem_support_iff p x).mpr hpx
    have hnonneg : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    split_ifs with hlt
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlt.le hnonneg
    · rw [mul_zero]
      exact mul_nonneg hnonneg (hX x hmem)

/-- Real probability of an event after a `PMF.bind` step equals the expectation of the
conditional probabilities. -/
theorem pmf_bind_toMeasure_real {α β : Type*} [Fintype α] [Finite β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (p : PMF α) (q : α → PMF β) (s : Set β) :
    (p.bind q).toMeasure.real s = ∑ a : α, (p a).toReal * (q a).toMeasure.real s := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  simp only [pmf_toMeasure_real_eq_sum, PMF.bind_apply, tsum_fintype]
  have hterm (b : β) :
      (∑ a : α, p a * q a b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
    rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)]
    refine Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  simp_rw [hterm]
  have hstep :
      (∑ b : β, if b ∈ s then ∑ a : α, (p a).toReal * (q a b).toReal else (0 : ℝ)) =
        ∑ b : β, ∑ a : α, if b ∈ s then (p a).toReal * (q a b).toReal else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> ring

/-- Real mass of a `Cslib.Probability.PMF.uniformOfFinset` atom. -/
theorem uniformOfFinset_toReal_apply {k : ℕ} (A : Finset (Fin k)) (hA : A.Nonempty) (i : Fin k) :
    (Cslib.Probability.PMF.uniformOfFinset A hA i).toReal =
      if i ∈ A then (A.card : ℝ)⁻¹ else 0 := by
  have h := Cslib.Probability.PMF.uniformOfFinset_apply A hA i
  by_cases hi : i ∈ A <;> simp [h, hi]

/-- Complement probability `1 - p(i)` for `uniformOfFinset`. -/
theorem one_sub_uniformOfFinset_toReal {k : ℕ} (A : Finset (Fin k)) (hA : A.Nonempty) (i : Fin k) :
    1 - (Cslib.Probability.PMF.uniformOfFinset A hA i).toReal =
      if i ∈ A then 1 - 1 / (A.card : ℝ) else 1 := by
  rw [uniformOfFinset_toReal_apply]
  split_ifs
  · rw [one_div]
  · rw [sub_zero]

/-- Core one-step expectation lower bound for any strategy where every happy neighbor sticks to
its color and every unhappy neighbor samples uniformly from a set of size at least `2`. -/
theorem expected_card_freeColors_ge_of_avail {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree + 1 ≤ k)
    (c : V → Fin k) (v : V) (A : V → Finset (Fin k)) (hA_ne : ∀ u, (A u).Nonempty)
    (hA_happy : ∀ u ∈ happyNeighbors G c v, A u = {c u})
    (hA_unhappy : ∀ u ∈ unhappyNeighbors G c v, 2 ≤ (A u).card) :
    let p := Cslib.Probability.PMF.pi fun u ↦
      Cslib.Probability.PMF.uniformOfFinset (A u) (hA_ne u)
    ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 4 ≤
      ∑ c' : V → Fin k, (p c').toReal * ((freeColors G c' v).card : ℝ) := by
  intro p
  let F := happyNeighborColors G c v
  let f := happyNeighborColorCount G c v
  let R : Finset (Fin k) := Finset.univ \ F
  have hF_card : F.card = f := (happyNeighborColorCount_eq_card G c v).symm
  have hfk : f + (unhappyNeighbors G c v).card ≤ G.maxDegree := by
    have := card_unhappyNeighbors_add_happyNeighborColorCount_le_maxDegree G c v
    omega
  have hR_card : R.card = k - f := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hF_card]
  have hR_pos : 1 ≤ R.card := by omega
  have hR_ne : R.Nonempty := Finset.card_pos.mp hR_pos
  have hexp_ge :
      ∑ i ∈ R, p.toMeasure.real {c' : V → Fin k | i ∈ freeColors G c' v} ≤
        ∑ c' : V → Fin k, (p c').toReal * ((freeColors G c' v).card : ℝ) := by
    have hcard_ge (c' : V → Fin k) :
        (∑ i ∈ R, if i ∈ freeColors G c' v then (1 : ℝ) else 0) ≤
          ((freeColors G c' v).card : ℝ) := by
      calc
        (∑ i ∈ R, if i ∈ freeColors G c' v then (1 : ℝ) else 0)
          ≤ ∑ i : Fin k, if i ∈ freeColors G c' v then (1 : ℝ) else 0 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_
            split_ifs <;> norm_num
        _ = ((freeColors G c' v).card : ℝ) := by
            simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    calc
      ∑ i ∈ R, p.toMeasure.real {c' : V → Fin k | i ∈ freeColors G c' v}
        = ∑ i ∈ R, ∑ c' : V → Fin k,
            if i ∈ freeColors G c' v then (p c').toReal else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pmf_toMeasure_real_eq_sum]
          rfl
      _ = ∑ c' : V → Fin k, (p c').toReal *
            ∑ i ∈ R, if i ∈ freeColors G c' v then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
      _ ≤ ∑ c' : V → Fin k, (p c').toReal * ((freeColors G c' v).card : ℝ) :=
          Finset.sum_le_sum fun c' _ ↦
            mul_le_mul_of_nonneg_left (hcard_ge c') ENNReal.toReal_nonneg
  have hprob_eq (i : Fin k) (hi : i ∈ R) :
      p.toMeasure.real {c' : V → Fin k | i ∈ freeColors G c' v} =
        ∏ u ∈ unhappyNeighbors G c v,
          if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1 := by
    have hset : {c' : V → Fin k | i ∈ freeColors G c' v} =
        {c' : V → Fin k | ∀ u ∈ G.neighborFinset v, c' u ≠ i} := by
      ext c'
      simp only [Set.mem_ofPred_eq, mem_freeColors, mem_neighborColors, not_exists, not_and]
    rw [hset, pmf_pi_prob_forall_ne]
    have hpart : G.neighborFinset v = happyNeighbors G c v ∪ unhappyNeighbors G c v := by
      ext u
      simp only [Finset.mem_union, mem_happyNeighbors, mem_unhappyNeighbors]
      tauto
    have hdisj : Disjoint (happyNeighbors G c v) (unhappyNeighbors G c v) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact ((mem_unhappyNeighbors G c v u).mp hu2).2 ((mem_happyNeighbors G c v u).mp hu1).2
    rw [hpart, Finset.prod_union hdisj]
    have hhappy_one :
        ∏ u ∈ happyNeighbors G c v,
          (1 - (Cslib.Probability.PMF.uniformOfFinset (A u) (hA_ne u) i).toReal) = 1 := by
      refine Finset.prod_eq_one fun u hu ↦ ?_
      rw [one_sub_uniformOfFinset_toReal, hA_happy u hu]
      refine ite_eq_right fun hmem ↦ ?_
      rw [Finset.mem_singleton] at hmem
      have hiF : i ∈ F := (mem_happyNeighborColors G c v i).mpr ⟨u, hu, hmem.symm⟩
      exact (Finset.mem_sdiff.mp hi).2 hiF
    rw [hhappy_one, one_mul]
    refine Finset.prod_congr rfl fun u _ ↦ one_sub_uniformOfFinset_toReal (A u) (hA_ne u) i
  have hterm_nonneg (i : Fin k) :
      0 ≤ ∏ u ∈ unhappyNeighbors G c v,
        if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1 := by
    refine Finset.prod_nonneg fun u hu ↦ ?_
    split_ifs
    · exact one_sub_inv_nonneg_of_two_le (hA_unhappy u hu)
    · exact zero_le_one
  have hprod_ge :
      ((1 / 4 : ℝ) ^ (unhappyNeighbors G c v).card) ≤
        ∏ i ∈ R, ∏ u ∈ unhappyNeighbors G c v,
          if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1 := by
    rw [Finset.prod_comm, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun u hu ↦ ?_
    have hm : 2 ≤ (A u).card := hA_unhappy u hu
    have hsub : (R.filter (· ∈ A u)).card ≤ (A u).card :=
      Finset.card_le_card fun i hi ↦ (Finset.mem_filter.mp hi).2
    exact (one_sub_inv_pow_ge_quarter hm).trans
      (prod_indicator_ge_pow R (A u) (one_sub_inv_nonneg_of_two_le hm) one_sub_inv_le_one hsub)
  have hR_pos_real : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_pos
  have hamgm :
      (R.card : ℝ) *
        (∏ i ∈ R, ∏ u ∈ unhappyNeighbors G c v,
          if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1) ^ ((R.card : ℝ)⁻¹) ≤
        ∑ i ∈ R, ∏ u ∈ unhappyNeighbors G c v,
          if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1 := by
    have h := geom_mean_le_arith_mean_uniform R hR_ne
      (fun i ↦ ∏ u ∈ unhappyNeighbors G c v,
        if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1)
      (fun i _ ↦ hterm_nonneg i)
    exact (le_div_iff₀' hR_pos_real).mp h
  have hrpow_ge : (1 / 4 : ℝ) ≤
      (∏ i ∈ R, ∏ u ∈ unhappyNeighbors G c v,
        if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1) ^ ((R.card : ℝ)⁻¹) := by
    have hexp_le : ((unhappyNeighbors G c v).card : ℝ) / (R.card : ℝ) ≤ 1 := by
      rw [div_le_one hR_pos_real]
      exact_mod_cast (by omega : (unhappyNeighbors G c v).card ≤ R.card)
    calc
      (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 4 : ℝ) ^ (((unhappyNeighbors G c v).card : ℝ) / (R.card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
      _ = ((1 / 4 : ℝ) ^ ((unhappyNeighbors G c v).card : ℝ)) ^ ((R.card : ℝ)⁻¹) := by
          rw [div_eq_mul_inv ((unhappyNeighbors G c v).card : ℝ), Real.rpow_mul (by norm_num)]
      _ = ((1 / 4 : ℝ) ^ (unhappyNeighbors G c v).card) ^ ((R.card : ℝ)⁻¹) := by
          rw [Real.rpow_natCast]
      _ ≤ (∏ i ∈ R, ∏ u ∈ unhappyNeighbors G c v,
            if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1) ^ ((R.card : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hprod_ge (by positivity)
  have hsum_ge : (R.card : ℝ) / 4 ≤
      ∑ i ∈ R, p.toMeasure.real {c' : V → Fin k | i ∈ freeColors G c' v} := by
    rw [Finset.sum_congr rfl fun i hi ↦ hprob_eq i hi]
    calc
      (R.card : ℝ) / 4 = (R.card : ℝ) * (1 / 4) := by ring
      _ ≤ (R.card : ℝ) *
            (∏ i ∈ R, ∏ u ∈ unhappyNeighbors G c v,
              if i ∈ A u then 1 - 1 / ((A u).card : ℝ) else 1) ^ ((R.card : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hrpow_ge hR_pos_real.le
      _ ≤ _ := hamgm
  rw [← hR_card]
  exact hsum_ge.trans hexp_ge

/-- Core Markov step turning an expectation lower bound `(k - f) / 4` into the `1 / 16`
probability lower bound for `|freeColors| ≥ (k - f) / 5`. -/
theorem prob_freeColors_ge_fifth_of_exp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree + 1 ≤ k)
    (c : V → Fin k) (v : V) (p : PMF (V → Fin k))
    (hsupp : ∀ c' ∈ p.support, (freeColors G c' v).card ≤ k - happyNeighborColorCount G c v)
    (hexp : ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 4 ≤
      ∑ c' : V → Fin k, (p c').toReal * ((freeColors G c' v).card : ℝ)) :
    (1 / 16 : ℝ) ≤
      p.toMeasure.real
        {c' : V → Fin k |
          ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤ ((freeColors G c' v).card : ℝ)} := by
  let M : ℝ := ((k - happyNeighborColorCount G c v : ℕ) : ℝ)
  have hM_pos : 0 < M := by
    have hfk := card_unhappyNeighbors_add_happyNeighborColorCount_le_maxDegree G c v
    dsimp only [M]
    exact_mod_cast (by omega : 0 < k - happyNeighborColorCount G c v)
  let X : (V → Fin k) → ℝ := fun c' ↦ M - ((freeColors G c' v).card : ℝ)
  have hX_nonneg : ∀ c' ∈ p.support, 0 ≤ X c' := by
    intro c' hc'
    dsimp only [X, M]
    have hle : ((freeColors G c' v).card : ℝ) ≤ ((k - happyNeighborColorCount G c v : ℕ) : ℝ) := by
      exact_mod_cast hsupp c' hc'
    linarith
  have hEX_le : ∑ c' : V → Fin k, (p c').toReal * X c' ≤ (3 / 4 : ℝ) * M := by
    have hsplit : ∑ c' : V → Fin k, (p c').toReal * X c' =
        M * (∑ c' : V → Fin k, (p c').toReal) -
          ∑ c' : V → Fin k, (p c').toReal * ((freeColors G c' v).card : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      dsimp only [X]
      ring
    rw [hsplit, pmf_sum_toReal_eq_one, mul_one]
    have hexp' : M / 4 ≤ ∑ c' : V → Fin k, (p c').toReal * ((freeColors G c' v).card : ℝ) := hexp
    linarith
  have hmarkov := pmf_markov_gt p X hX_nonneg (a := (4 / 5 : ℝ) * M)
  have hbad_le : p.toMeasure.real {c' | (4 / 5 : ℝ) * M < X c'} ≤ 15 / 16 := by
    have h1 : (4 / 5 : ℝ) * M * p.toMeasure.real {c' | (4 / 5 : ℝ) * M < X c'} ≤
        (3 / 4 : ℝ) * M := hmarkov.trans hEX_le
    nlinarith
  have hcompl :
      {c' : V → Fin k | M / 5 ≤ ((freeColors G c' v).card : ℝ)} =
        {c' : V → Fin k | (4 / 5 : ℝ) * M < X c'}ᶜ := by
    ext c'
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, X]
    constructor <;> intro h <;> linarith
  change (1 / 16 : ℝ) ≤ p.toMeasure.real {c' : V → Fin k | M / 5 ≤ ((freeColors G c' v).card : ℝ)}
  rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  linarith

/-- Generic Markov-chain two-step unhappy-probability contraction from a two-step kernel lower
bound (reused by both the Frugal and Greedy analyses). -/
theorem two_step_unhappy_contraction_of_kernel {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ}
    (ν : Measure (V → Fin k)) [IsProbabilityMeasure ν]
    (step : (V → Fin k) → PMF (V → Fin k))
    (hmono : ∀ c c', c' ∈ (step c).support → ∀ v, isHappy G c v → isHappy G c' v)
    {p : ℝ} (hp1 : p ≤ 1)
    (v : V)
    (htwo : ∀ c, ¬ isHappy G c v →
      p ≤ ((step c).bind step).toMeasure.real {c'' : V → Fin k | isHappy G c'' v})
    (m : ℕ) :
    (TauCeti.Probability.markovChainLaw ν (Kernel.ofPMF step)).real
        {ω | ¬ isHappy G (ω (m + 2)) v} ≤
      (1 - p) *
        (TauCeti.Probability.markovChainLaw ν (Kernel.ofPMF step)).real
          {ω | ¬ isHappy G (ω m) v} := by
  classical
  let κ := Kernel.ofPMF step
  let P := TauCeti.Probability.markovChainLaw ν κ
  have hmap_m2 : P.map (fun ω ↦ ω (m + 2)) = (κ ∘ₖ κ) ∘ₘ (P.map (fun ω ↦ ω m)) := by
    rw [show m + 2 = (m + 1) + 1 from rfl,
      TauCeti.Probability.markovChainLaw_map_eval_succ ν κ (m + 1),
      TauCeti.Probability.markovChainLaw_map_eval_succ ν κ m,
      Measure.comp_assoc]
  have hκ2 : κ ∘ₖ κ = Kernel.ofPMF (fun c ↦ (step c).bind step) :=
    Kernel.ofPMF_comp_ofPMF step step
  let U : Set (V → Fin k) := {c | ¬ isHappy G c v}
  have hU : MeasurableSet U := MeasurableSet.of_discrete
  have hpre_m : {ω : ℕ → (V → Fin k) | ¬ isHappy G (ω m) v} = (fun ω ↦ ω m) ⁻¹' U := rfl
  have hpre_m2 : {ω : ℕ → (V → Fin k) | ¬ isHappy G (ω (m + 2)) v} =
      (fun ω ↦ ω (m + 2)) ⁻¹' U := rfl
  have hbound_enn : P {ω | ¬ isHappy G (ω (m + 2)) v} ≤
      ENNReal.ofReal (1 - p) * P {ω | ¬ isHappy G (ω m) v} := by
    rw [hpre_m2, ← Measure.map_apply (measurable_pi_apply (m + 2)) hU, hmap_m2,
      hκ2, Measure.bind_apply hU (Kernel.measurable _).aemeasurable]
    have hpt (c : V → Fin k) :
        Kernel.ofPMF (fun c ↦ (step c).bind step) c U ≤
          ENNReal.ofReal (1 - p) * U.indicator (1 : (V → Fin k) → ℝ≥0∞) c := by
      rw [Kernel.ofPMF_apply]
      by_cases hc : isHappy G c v
      · have hnotU : c ∉ U := by simp [U, hc]
        rw [Set.indicator_of_notMem hnotU, mul_zero]
        have hzero : ((step c).bind step).toMeasure U = 0 := by
          rw [PMF.toMeasure_apply_eq_zero_iff _ hU, Set.disjoint_left]
          intro c'' hc'' hU''
          rw [PMF.mem_support_bind_iff] at hc''
          rcases hc'' with ⟨c', hc', hc''⟩
          exact hU'' (hmono c' c'' hc'' v (hmono c c' hc' v hc))
        rw [hzero]
      · have hmemU : c ∈ U := hc
        rw [Set.indicator_of_mem hmemU, Pi.one_apply, mul_one]
        have hreal : ((step c).bind step).toMeasure.real U ≤ 1 - p := by
          have hUc : U = {c'' : V → Fin k | isHappy G c'' v}ᶜ := by ext c''; simp [U]
          rw [hUc, measureReal_compl MeasurableSet.of_discrete, probReal_univ]
          linarith [htwo c hc]
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ U)]
        exact ENNReal.ofReal_le_ofReal hreal
    calc
      ∫⁻ c, Kernel.ofPMF (fun c ↦ (step c).bind step) c U ∂(P.map (fun ω ↦ ω m))
        ≤ ∫⁻ c, ENNReal.ofReal (1 - p) * U.indicator (1 : (V → Fin k) → ℝ≥0∞) c
            ∂(P.map (fun ω ↦ ω m)) := lintegral_mono hpt
      _ = ENNReal.ofReal (1 - p) * (P.map (fun ω ↦ ω m)) U := by
          rw [lintegral_const_mul _ (measurable_one.indicator hU), lintegral_indicator hU,
            Pi.one_def, lintegral_one, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal (1 - p) * P {ω | ¬ isHappy G (ω m) v} := by
          rw [hpre_m, Measure.map_apply (measurable_pi_apply m) hU]
  have hfin : ENNReal.ofReal (1 - p) * P {ω | ¬ isHappy G (ω m) v} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hfin hbound_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hreal
  exact hreal

end ProductPMFLemmas

section FrugalBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One-step expectation lower bound for the Frugal strategy (Section 2, line 368). -/
theorem expected_card_freeColors_ge_frugal [DecidableEq V] {k : ℕ} (hk : G.maxDegree + 1 ≤ k)
    (c : V → Fin k) (v : V) :
    ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 4 ≤
      ∑ c' : V → Fin k, (frugalStepPMF G k c c').toReal * ((freeColors G c' v).card : ℝ) := by
  have hstep : frugalStepPMF G k c = Cslib.Probability.PMF.pi fun u ↦
      Cslib.Probability.PMF.uniformOfFinset (frugalAvailColors G c u)
        (frugalAvailColors_nonempty G c u) := by
    rw [frugalStepPMF_eq_pi]
    congr 1
    funext u
    exact frugalPlayerPMF_eq_uniformOfFinset G k c u
  rw [hstep]
  exact expected_card_freeColors_ge_of_avail G hk c v (frugalAvailColors G c)
    (frugalAvailColors_nonempty G c)
    (fun u hu ↦ frugalAvailColors_of_isHappy G c ((mem_happyNeighbors G c v u).mp hu).2)
    (fun u hu ↦ two_le_card_frugalAvailColors G hk c ((mem_unhappyNeighbors G c v u).mp hu).2)

/-- Sharp repair of Lemma 1 (``) for the free-color set
`[k] \ 𝒞_{t+1}(v)` (which is bounded above by `k - f_t(v)` and contained in `candidateColors`). -/
theorem frugal_first_round_freeColors {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k) (v : V) :
    (1 / 16 : ℝ) ≤
      (frugalStepPMF G k c).toMeasure.real
        {c' : V → Fin k |
          ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤ ((freeColors G c' v).card : ℝ)} := by
  classical
  refine prob_freeColors_ge_fifth_of_exp G hk c v (frugalStepPMF G k c) ?_
    (expected_card_freeColors_ge_frugal G hk c v)
  intro c' hc'
  exact card_freeColors_le_sub_happyNeighborColorCount G c c'
    ((mem_support_frugalStepPMF_iff G k c c').mp hc') v

/-- Sharp repair of Lemma 1 (``) for the candidate-color set
`{c_{t+1}(v)} ∪ ([k] \ 𝒞_{t+1}(v))` (coinciding with `𝒜_{t+1}(v)` on `U_{t+1}`). -/
theorem frugal_first_round_candidateColors {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k)
    (v : V) :
    (1 / 16 : ℝ) ≤
      (frugalStepPMF G k c).toMeasure.real
        {c' : V → Fin k |
          ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤
            ((candidateColors G c' v).card : ℝ)} := by
  refine (frugal_first_round_freeColors G hk c v).trans ?_
  refine measureReal_mono ?_
  intro c' hc'
  simp only [Set.mem_ofPred_eq] at hc' ⊢
  have hle : ((freeColors G c' v).card : ℝ) ≤ ((candidateColors G c' v).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (freeColors_subset_candidateColors G c' v)
  exact hc'.trans hle

/-- Disjunctive repair of Lemma 1 (``) in terms of the literal
`frugalAvailColors`: either `v` is already happy after the step, or
`|𝒜_{t+1}(v)| ≥ (k - f_t(v)) / 5`. -/
theorem frugal_first_round_disjunctive {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k)
    (v : V) :
    (1 / 16 : ℝ) ≤
      (frugalStepPMF G k c).toMeasure.real
        {c' : V → Fin k |
          isHappy G c' v ∨
            ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤
              ((frugalAvailColors G c' v).card : ℝ)} := by
  refine (frugal_first_round_candidateColors G hk c v).trans ?_
  refine measureReal_mono ?_
  intro c' hc'
  simp only [Set.mem_ofPred_eq] at hc' ⊢
  by_cases hh : isHappy G c' v
  · exact Or.inl hh
  · right
    rwa [frugalAvailColors_of_not_isHappy G c' hh]

/-- One-step conditional happiness lower bound for an unhappy player (Section 2, line 458):
`π_{t+2} ≥ (1/4)^(|S|/|A|) * (e⁻¹)^(|D|/|A|)`. -/
theorem frugal_second_round_conditional_lower {k : ℕ} (hk : G.maxDegree + 1 ≤ k)
    (c : V → Fin k) {v : V} (hv : ¬ isHappy G c v) :
    (1 / 4 : ℝ) ^ (((sameColorUnhappyNeighbors G c v).card : ℝ) /
        ((frugalAvailColors G c v).card : ℝ)) *
      (Real.exp 1)⁻¹ ^ (((diffColorUnhappyNeighbors G c v).card : ℝ) /
        ((frugalAvailColors G c v).card : ℝ)) ≤
      (frugalStepPMF G k c).toMeasure.real {c' : V → Fin k | isHappy G c' v} := by
  classical
  let A := frugalAvailColors G c v
  let S := sameColorUnhappyNeighbors G c v
  let D := diffColorUnhappyNeighbors G c v
  have hA_two : 2 ≤ A.card := two_le_card_frugalAvailColors G hk c hv
  have hA_ne : A.Nonempty := frugalAvailColors_nonempty G c v
  let q (i : Fin k) (u : V) : ℝ := 1 - (frugalPlayerPMF G k c u i).toReal
  have hq_eq (i : Fin k) (u : V) :
      q i u = if i ∈ frugalAvailColors G c u then
        1 - 1 / ((frugalAvailColors G c u).card : ℝ) else 1 := by
    dsimp only [q]
    rw [frugalPlayerPMF_eq_uniformOfFinset, one_sub_uniformOfFinset_toReal]
  have hq_nonneg (i : Fin k) {u : V} (hu : u ∈ unhappyNeighbors G c v) : 0 ≤ q i u := by
    rw [hq_eq]
    split_ifs
    · exact one_sub_inv_nonneg_of_two_le
        (two_le_card_frugalAvailColors G hk c ((mem_unhappyNeighbors G c v u).mp hu).2)
    · exact zero_le_one
  have hpi_eq :
      (frugalStepPMF G k c).toMeasure.real {c' : V → Fin k | isHappy G c' v} =
        (∑ i ∈ A, (∏ u ∈ S, q i u) * (∏ u ∈ D, q i u)) / (A.card : ℝ) := by
    rw [frugalStepPMF_eq_pi, pmf_pi_prob_isHappy]
    have hsum : (∑ i : Fin k,
        (frugalPlayerPMF G k c v i).toReal * ∏ u ∈ G.neighborFinset v, q i u) =
        ∑ i ∈ A, (A.card : ℝ)⁻¹ * ∏ u ∈ G.neighborFinset v, q i u := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [frugalPlayerPMF_eq_uniformOfFinset, uniformOfFinset_toReal_apply, ite_eq_left hi]
      · intro i _ hi
        rw [frugalPlayerPMF_eq_uniformOfFinset, uniformOfFinset_toReal_apply, ite_eq_right hi,
          zero_mul]
    rw [hsum, ← Finset.mul_sum, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpart : G.neighborFinset v = happyNeighbors G c v ∪ unhappyNeighbors G c v := by
      ext u
      simp only [Finset.mem_union, mem_happyNeighbors, mem_unhappyNeighbors]
      tauto
    have hdisj : Disjoint (happyNeighbors G c v) (unhappyNeighbors G c v) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact ((mem_unhappyNeighbors G c v u).mp hu2).2 ((mem_happyNeighbors G c v u).mp hu1).2
    rw [hpart, Finset.prod_union hdisj]
    have hhappy_one : ∏ u ∈ happyNeighbors G c v, q i u = 1 := by
      refine Finset.prod_eq_one fun u hu ↦ ?_
      rw [hq_eq, frugalAvailColors_of_isHappy G c ((mem_happyNeighbors G c v u).mp hu).2]
      refine ite_eq_right fun hmem ↦ ?_
      rw [Finset.mem_singleton] at hmem
      exact not_mem_happyNeighborColors_of_mem_frugalAvailColors G c v hi
        ((mem_happyNeighborColors G c v i).mpr ⟨u, hu, hmem.symm⟩)
    rw [hhappy_one, one_mul, ← sameColor_union_diffColor G c v,
      Finset.prod_union (disjoint_sameColor_diffColor G c v)]
  have hS_nonneg (i : Fin k) : 0 ≤ ∏ u ∈ S, q i u :=
    Finset.prod_nonneg fun u hu ↦ hq_nonneg i ((mem_sameColorUnhappyNeighbors G c v u).mp hu).1
  have hD_nonneg (i : Fin k) : 0 ≤ ∏ u ∈ D, q i u :=
    Finset.prod_nonneg fun u hu ↦ hq_nonneg i ((mem_diffColorUnhappyNeighbors G c v u).mp hu).1
  have hamgm :
      (∏ i ∈ A, ∏ u ∈ S, q i u) ^ ((A.card : ℝ)⁻¹) *
        (∏ i ∈ A, ∏ u ∈ D, q i u) ^ ((A.card : ℝ)⁻¹) ≤
        (∑ i ∈ A, (∏ u ∈ S, q i u) * (∏ u ∈ D, q i u)) / (A.card : ℝ) := by
    rw [← Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ hS_nonneg i)
      (Finset.prod_nonneg fun i _ ↦ hD_nonneg i), ← Finset.prod_mul_distrib]
    exact geom_mean_le_arith_mean_uniform A hA_ne
      (fun i ↦ (∏ u ∈ S, q i u) * (∏ u ∈ D, q i u))
      (fun i _ ↦ mul_nonneg (hS_nonneg i) (hD_nonneg i))
  have hS_bound : (1 / 4 : ℝ) ^ S.card ≤ ∏ i ∈ A, ∏ u ∈ S, q i u := by
    rw [Finset.prod_comm, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun u hu ↦ ?_
    have hunh_u : ¬ isHappy G c u :=
      ((mem_unhappyNeighbors G c v u).mp ((mem_sameColorUnhappyNeighbors G c v u).mp hu).1).2
    have hm : 2 ≤ (frugalAvailColors G c u).card := two_le_card_frugalAvailColors G hk c hunh_u
    have hsub : (A.filter (· ∈ frugalAvailColors G c u)).card ≤ (frugalAvailColors G c u).card :=
      Finset.card_le_card fun i hi ↦ (Finset.mem_filter.mp hi).2
    rw [Finset.prod_congr rfl fun i _ ↦ hq_eq i u]
    exact (one_sub_inv_pow_ge_quarter hm).trans
      (prod_indicator_ge_pow A (frugalAvailColors G c u)
        (one_sub_inv_nonneg_of_two_le hm) one_sub_inv_le_one hsub)
  have hD_bound : (Real.exp 1)⁻¹ ^ D.card ≤ ∏ i ∈ A, ∏ u ∈ D, q i u := by
    rw [Finset.prod_comm, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (Real.exp_pos 1).le) fun u hu ↦ ?_
    have hunh_u : ¬ isHappy G c u :=
      ((mem_unhappyNeighbors G c v u).mp ((mem_diffColorUnhappyNeighbors G c v u).mp hu).1).2
    have hm : 2 ≤ (frugalAvailColors G c u).card := two_le_card_frugalAvailColors G hk c hunh_u
    have hcu_not_mem : c u ∉ A :=
      neighbor_color_not_mem_frugalAvailColors_of_mem_diffColor G c hu
    have hsub_erase : A.filter (· ∈ frugalAvailColors G c u) ⊆
        (frugalAvailColors G c u).erase (c u) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      refine Finset.mem_erase.mpr ⟨?_, hi.2⟩
      intro heq
      exact hcu_not_mem (heq ▸ hi.1)
    have hsub : (A.filter (· ∈ frugalAvailColors G c u)).card ≤
        (frugalAvailColors G c u).card - 1 := by
      calc
        (A.filter (· ∈ frugalAvailColors G c u)).card
          ≤ ((frugalAvailColors G c u).erase (c u)).card := Finset.card_le_card hsub_erase
        _ = (frugalAvailColors G c u).card - 1 :=
          Finset.card_erase_of_mem (self_mem_frugalAvailColors G c u)
    rw [Finset.prod_congr rfl fun i _ ↦ hq_eq i u]
    exact (one_sub_inv_pow_sub_one_ge_inv_exp hm).trans
      (prod_indicator_ge_pow A (frugalAvailColors G c u)
        (one_sub_inv_nonneg_of_two_le hm) one_sub_inv_le_one hsub)
  rw [hpi_eq]
  refine le_trans ?_ hamgm
  have he_nonneg : (0 : ℝ) ≤ (Real.exp 1)⁻¹ := inv_nonneg.mpr (Real.exp_pos 1).le
  refine mul_le_mul ?_ ?_ (Real.rpow_nonneg he_nonneg _)
    (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hS_nonneg i) _)
  · calc
      (1 / 4 : ℝ) ^ ((S.card : ℝ) / (A.card : ℝ))
        = ((1 / 4 : ℝ) ^ (S.card : ℝ)) ^ ((A.card : ℝ)⁻¹) := by
          rw [div_eq_mul_inv (S.card : ℝ), Real.rpow_mul (by norm_num)]
      _ = ((1 / 4 : ℝ) ^ S.card) ^ ((A.card : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ ≤ (∏ i ∈ A, ∏ u ∈ S, q i u) ^ ((A.card : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hS_bound (by positivity)
  · calc
      (Real.exp 1)⁻¹ ^ ((D.card : ℝ) / (A.card : ℝ))
        = ((Real.exp 1)⁻¹ ^ (D.card : ℝ)) ^ ((A.card : ℝ)⁻¹) := by
          rw [div_eq_mul_inv (D.card : ℝ), Real.rpow_mul he_nonneg]
      _ = ((Real.exp 1)⁻¹ ^ D.card) ^ ((A.card : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ ≤ (∏ i ∈ A, ∏ u ∈ D, q i u) ^ ((A.card : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg he_nonneg _) hD_bound (by positivity)

/-- On the good event `|𝒜(v)| ≥ (k - |H(v)|) / 5`, an unhappy player becomes happy in one Frugal
step with probability at least `1 / (4 * e^5)` (Section 2, line 473). -/
theorem frugal_second_round_given_good {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k)
    {v : V} (hv : ¬ isHappy G c v)
    (hgood : ((k - (happyNeighbors G c v).card : ℕ) : ℝ) / 5 ≤
      ((frugalAvailColors G c v).card : ℝ)) :
    (1 / (4 * Real.exp 5) : ℝ) ≤
      (frugalStepPMF G k c).toMeasure.real {c' : V → Fin k | isHappy G c' v} := by
  have hA_pos : (0 : ℝ) < ((frugalAvailColors G c v).card : ℝ) := by
    have := two_le_card_frugalAvailColors G hk c hv
    exact_mod_cast (by omega : 0 < (frugalAvailColors G c v).card)
  have hS_ratio :
      ((sameColorUnhappyNeighbors G c v).card : ℝ) / ((frugalAvailColors G c v).card : ℝ) ≤ 1 := by
    rw [div_le_one hA_pos]
    exact_mod_cast card_sameColor_le_card_frugalAvailColors G hk c hv
  have hD_ratio :
      ((diffColorUnhappyNeighbors G c v).card : ℝ) / ((frugalAvailColors G c v).card : ℝ) ≤ 5 := by
    rw [div_le_iff₀ hA_pos]
    have hD_le : ((diffColorUnhappyNeighbors G c v).card : ℝ) ≤
        ((k - (happyNeighbors G c v).card : ℕ) : ℝ) := by
      exact_mod_cast card_diffColor_le_sub_card_happyNeighbors G hk c v
    linarith
  have hS_ge : (1 / 4 : ℝ) ≤
      (1 / 4 : ℝ) ^ (((sameColorUnhappyNeighbors G c v).card : ℝ) /
        ((frugalAvailColors G c v).card : ℝ)) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hS_ratio
  have hD_ge : (Real.exp 5)⁻¹ ≤
      (Real.exp 1)⁻¹ ^ (((diffColorUnhappyNeighbors G c v).card : ℝ) /
        ((frugalAvailColors G c v).card : ℝ)) := by
    have he1 : (Real.exp 1)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.exp_pos 1)]
      exact Real.one_le_exp zero_le_one
    have hexp5 : (Real.exp 5)⁻¹ = (Real.exp 1)⁻¹ ^ (5 : ℝ) := by
      rw [Real.inv_rpow (Real.exp_pos 1).le, ← Real.exp_mul]
      norm_num
    rw [hexp5]
    exact Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr (Real.exp_pos 1)) he1 hD_ratio
  have hprod : (1 / (4 * Real.exp 5) : ℝ) = (1 / 4 : ℝ) * (Real.exp 5)⁻¹ := by
    ring
  rw [hprod]
  exact (mul_le_mul hS_ge hD_ge (by positivity) (by positivity)).trans
    (frugal_second_round_conditional_lower G hk c hv)

/-- Two-step kernel lower bound for Lemma 2 (``): starting from ANY
configuration `c`, two Frugal steps make `v` happy with probability at least
`1 / (2^6 * e^5)`. -/
theorem frugal_two_step_happy_prob_ge {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (c : V → Fin k)
    (v : V) :
    (1 / (2 ^ 6 * Real.exp 5) : ℝ) ≤
      ((frugalStepPMF G k c).bind (frugalStepPMF G k)).toMeasure.real
        {c'' : V → Fin k | isHappy G c'' v} := by
  classical
  rw [pmf_bind_toMeasure_real]
  let E : Set (V → Fin k) :=
    {c' | ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤
      ((candidateColors G c' v).card : ℝ)}
  have hgood_step (c' : V → Fin k) (hc'_supp : c' ∈ (frugalStepPMF G k c).support) (hc' : c' ∈ E) :
      (1 / (4 * Real.exp 5) : ℝ) ≤
        (frugalStepPMF G k c').toMeasure.real {c'' : V → Fin k | isHappy G c'' v} := by
    by_cases hh : isHappy G c' v
    · have hprob1 :
          (frugalStepPMF G k c').toMeasure.real {c'' : V → Fin k | isHappy G c'' v} = 1 := by
        have hcompl :
            (frugalStepPMF G k c').toMeasure {c'' : V → Fin k | ¬ isHappy G c'' v} = 0 := by
          rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
          intro c'' hc'' hnot
          exact hnot (isHappy_of_frugal_step G c' c''
            ((mem_support_frugalStepPMF_iff G k c' c'').mp hc'') hh).1
        have hset : {c'' : V → Fin k | isHappy G c'' v} =
            {c'' : V → Fin k | ¬ isHappy G c'' v}ᶜ := by
          ext c''
          simp
        rw [hset, measureReal_compl MeasurableSet.of_discrete, probReal_univ, Measure.real,
          hcompl, ENNReal.toReal_zero, sub_zero]
      rw [hprob1]
      have hexp : (1 : ℝ) ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
      rw [div_le_one (by positivity)]
      linarith
    · have hstep := (mem_support_frugalStepPMF_iff G k c c').mp hc'_supp
      have hf_le : happyNeighborColorCount G c v ≤ (happyNeighbors G c' v).card :=
        (happyNeighborColorCount_le_card_happyNeighbors G c v).trans
          (Finset.card_le_card (happyNeighbors_subset_of_frugal_step G c c' hstep v))
      have hk_sub : ((k - (happyNeighbors G c' v).card : ℕ) : ℝ) ≤
          ((k - happyNeighborColorCount G c v : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_left hf_le k
      have hgood' : ((k - (happyNeighbors G c' v).card : ℕ) : ℝ) / 5 ≤
          ((frugalAvailColors G c' v).card : ℝ) := by
        rw [frugalAvailColors_of_not_isHappy G c' hh]
        have hc'E : ((k - happyNeighborColorCount G c v : ℕ) : ℝ) / 5 ≤
            ((candidateColors G c' v).card : ℝ) := hc'
        linarith
      exact frugal_second_round_given_good G hk c' hh hgood'
  have hsum_ge :
      (1 / (4 * Real.exp 5) : ℝ) * (frugalStepPMF G k c).toMeasure.real E ≤
        ∑ c' : V → Fin k, (frugalStepPMF G k c c').toReal *
          (frugalStepPMF G k c').toMeasure.real {c'' : V → Fin k | isHappy G c'' v} := by
    rw [pmf_toMeasure_real_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun c' _ ↦ ?_
    by_cases hpc' : frugalStepPMF G k c c' = 0
    · simp [hpc']
    · have hsupp : c' ∈ (frugalStepPMF G k c).support := (PMF.mem_support_iff _ _).mpr hpc'
      split_ifs with hE
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hgood_step c' hsupp hE) ENNReal.toReal_nonneg
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg
  have hE_ge := frugal_first_round_candidateColors G hk c v
  have hconst : (1 / (2 ^ 6 * Real.exp 5) : ℝ) = (1 / (4 * Real.exp 5) : ℝ) * (1 / 16) := by
    ring
  rw [hconst]
  exact (mul_le_mul_of_nonneg_left hE_ge (by positivity)).trans hsum_ge

/-- Unconditional two-step contraction of the unhappiness probability under the Frugal strategy. -/
theorem frugal_two_step_unhappy_contraction {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) (m : ℕ) :
    (frugalLaw G k (by omega)).real {ω | ¬ isHappy G (ω (m + 2)) v} ≤
      (1 - 1 / (2 ^ 6 * Real.exp 5)) *
        (frugalLaw G k (by omega)).real {ω | ¬ isHappy G (ω m) v} := by
  have hk0 : 0 < k := by omega
  have hp1 : (1 / (2 ^ 6 * Real.exp 5) : ℝ) ≤ 1 := by
    have hexp : (1 : ℝ) ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
    rw [div_le_one (by positivity)]
    linarith
  simp only [frugalLaw_eq_markovChainLaw, frugalKernel_eq_ofPMF]
  exact two_step_unhappy_contraction_of_kernel G (frugalInitPMF k hk0).toMeasure
    (frugalStepPMF G k)
    (fun c c' hc' u hu ↦
      (isHappy_of_frugal_step G c c' ((mem_support_frugalStepPMF_iff G k c c').mp hc') hu).1)
    hp1 v (fun c _ ↦ frugal_two_step_happy_prob_ge G hk c v) m

/-- **Lemma 2 (``, Section 2, lines 398–403)**:
For every round `t ≥ 1` and every player `v` with positive probability of being unhappy after
round `t`, `P(v ∈ H_{t+2} | v ∈ U_t) ≥ 1 / (2^6 * e^5)`.
(Here `ω (t - 1)` is round `t` and `ω (t + 1)` is round `t + 2`.) -/
theorem frugal_second_round {k : ℕ} (hk : G.maxDegree + 1 ≤ k) (v : V) (t : ℕ) (ht : 1 ≤ t)
    (hpos : (frugalLaw G k (by omega : 0 < k)) {ω | ¬ isHappy G (ω (t - 1)) v} ≠ 0) :
    (1 / (2 ^ 6 * Real.exp 5) : ℝ) ≤
      ((frugalLaw G k (by omega : 0 < k))[| {ω | ¬ isHappy G (ω (t - 1)) v}]).real
        {ω | isHappy G (ω (t + 1)) v} := by
  have hk0 : 0 < k := by omega
  let P := frugalLaw G k hk0
  let A : Set (ℕ → (V → Fin k)) := {ω | ¬ isHappy G (ω (t - 1)) v}
  let B : Set (ℕ → (V → Fin k)) := {ω | isHappy G (ω (t + 1)) v}
  let C : Set (ℕ → (V → Fin k)) := {ω | ¬ isHappy G (ω (t + 1)) v}
  have hAm : MeasurableSet A := measurableSet_eval_pred k (t - 1) (fun c ↦ ¬ isHappy G c v)
  have hCm : MeasurableSet C := measurableSet_eval_pred k (t + 1) (fun c ↦ ¬ isHappy G c v)
  have hAC_eq : P (A ∩ C) = P C := by
    refine measure_congr ?_
    filter_upwards [ae_frugal_happy_mono G k hk0] with ω hmono
    exact ⟨fun h ↦ h.2, fun hC ↦ ⟨fun hA ↦ hC (hmono v (t - 1) (t + 1) (by omega) hA), hC⟩⟩
  have hpart : P (A ∩ B) + P (A ∩ C) = P A := by
    have hdisj : Disjoint (A ∩ B) (A ∩ C) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.2 h1.2
    have hunion : (A ∩ B) ∪ (A ∩ C) = A := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, A, B, C]
      tauto
    rw [← measure_union hdisj (hAm.inter hCm), hunion]
  have hpart_real : P.real (A ∩ B) + P.real C = P.real A := by
    have h := congrArg ENNReal.toReal hpart
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hAC_eq] at h
    exact h
  have hcontr : P.real C ≤ (1 - 1 / (2 ^ 6 * Real.exp 5)) * P.real A := by
    have h := frugal_two_step_unhappy_contraction G hk v (t - 1)
    have ht_eq : t - 1 + 2 = t + 1 := by omega
    simpa [P, A, C, ht_eq] using h
  have hAB_ge : (1 / (2 ^ 6 * Real.exp 5)) * P.real A ≤ P.real (A ∩ B) := by
    linarith
  have hcond_eq : (P[|A]).real B = P.real (A ∩ B) / P.real A := by
    rw [Measure.real, cond_apply hAm, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    rfl
  have hPA_pos : 0 < P.real A := ENNReal.toReal_pos hpos (measure_ne_top P A)
  rw [hcond_eq, le_div_iff₀ hPA_pos]
  exact hAB_ge

end FrugalBounds

end Papers.arxiv_2106_00402
