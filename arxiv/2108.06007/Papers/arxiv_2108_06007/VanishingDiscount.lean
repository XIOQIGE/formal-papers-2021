module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jie Gong, Jianhang Zhu, Xiang Chen, and Xiao Ma, "Sleep, Sense or Transmit: Energy-Age Tradeoff
   for Status Update with Two-Thresholds Optimal Policy", arXiv:2108.06007 (v1),
   https://arxiv.org/abs/2108.06007. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2108_06007.ActionElimination

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Vanishing-Discount Convergence and Average-Cost Optimality

Formalization of Proposition 2, Appendix C,
and average-cost elimination of `.senseOnly` (Eq. (18)) from `arXiv:2108.06007v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Relative discounted value**:
  `relDiscVal`, `relDiscVal_def`, `relDiscVal_apply`, `relDiscVal_init`, `relDiscVal_nonneg`.
- **First-passage bound & Sennott Condition (3) (`AgeVSenergy.tex:646`)**:
  `firstPassageBound`, `firstPassageBound_def`, `firstPassageBound_apply`,
  `firstPassageBound_eq_paper`, `relDiscVal_le_firstPassageBound`,
  `one_sub_mul_optDiscVal_init_le`.
- **Abelian-Cesàro inequality & vanishing discount**:
  `abelian_limsup_le`, `vanishing_discount_converges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06007

open MeasureTheory ProbabilityTheory

/-! ### Relative Discounted Value Function and Sennott Condition (2) -/

/-- Relative `α`-discounted value function `h_α(x) = J_α(x) - J_α(1, 1)`. -/
@[expose]
noncomputable def relDiscVal (params : StatusUpdateParams) (α : ℝ) (x : AoIState) : ℝ :=
  optDiscVal params α x - optDiscVal params α AoIState.init

theorem relDiscVal_def (params : StatusUpdateParams) (α : ℝ) :
    relDiscVal params α = fun x ↦ optDiscVal params α x - optDiscVal params α AoIState.init := rfl

@[simp, grind =]
theorem relDiscVal_apply (params : StatusUpdateParams) (α : ℝ) (x : AoIState) :
    relDiscVal params α x = optDiscVal params α x - optDiscVal params α AoIState.init := by rfl

/-- Relative discounted value at the initial state `(1, 1)` vanishes. -/
theorem relDiscVal_init (params : StatusUpdateParams) (α : ℝ) :
    relDiscVal params α AoIState.init = 0 := by simp

private lemma optDiscValExt_le_of_le (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    optDiscValExt params α i₁ j₁ ≤ optDiscValExt params α i₂ j₂ := by
  have hi_le : optDiscValExt params α i₁ j₁ ≤ optDiscValExt params α i₂ j₁ := by
    induction i₂, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => linarith [ih, optDiscValExt_mono_i params hα0 hα1 m j₁]
  have hj_le : optDiscValExt params α i₂ j₁ ≤ optDiscValExt params α i₂ j₂ := by
    induction j₂, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => linarith [ih, optDiscValExt_mono_j params hα0 hα1 i₂ m]
  exact hi_le.trans hj_le

private lemma nat_cast_le_optDiscValExt_sub (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    (j : ℝ) ≤ optDiscValExt params α i (j + 1) - optDiscValExt params α i 1 := by
  induction j with
  | zero => simp
  | succ m ih => push_cast; linarith [ih, optDiscValExt_mono_j params hα0 hα1 i (m + 1)]

/-- Sennott Condition (2): `h_α(x) = J_α(x) - J_α(1, 1) ≥ 0` for all `α ∈ [0, 1)` and
`x ∈ \mathcal{A}`. -/
theorem relDiscVal_nonneg (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) : 0 ≤ relDiscVal params α x := by
  rw [relDiscVal_apply, optDiscVal_def, optDiscVal_def, AoIState.init_aoiT, AoIState.init_aoiR]
  linarith [optDiscValExt_le_of_le params hα0 hα1 x.one_le_aoiT x.one_le_aoiR]

/-! ### First-Passage Upper Bound and Sennott Condition (3) -/

/-- First-passage upper bound `M_x` on `h_α(x)` from state `x` to `(1, 1)` under repeated
sense-and-transmit (Appendix C, `AgeVSenergy.tex:646`). -/
noncomputable def firstPassageBound (params : StatusUpdateParams) (x : AoIState) : ℝ :=
  ((x.aoiR : ℝ) + params.ω * (params.eS + params.eT)) / (1 - params.p) +
    params.p / (1 - params.p) ^ 2

theorem firstPassageBound_def (params : StatusUpdateParams) :
    firstPassageBound params = fun x ↦
      ((x.aoiR : ℝ) + params.ω * (params.eS + params.eT)) / (1 - params.p) +
        params.p / (1 - params.p) ^ 2 := by rfl

@[simp, grind =]
theorem firstPassageBound_apply (params : StatusUpdateParams) (x : AoIState) :
    firstPassageBound params x =
      ((x.aoiR : ℝ) + params.ω * (params.eS + params.eT)) / (1 - params.p) +
        params.p / (1 - params.p) ^ 2 := by rfl

/-- Algebraic equivalence of `firstPassageBound` with the closed-form first-passage expected
cost formula `G(x, (1, 1))` in Appendix C. -/
theorem firstPassageBound_eq_paper (params : StatusUpdateParams) (x : AoIState) :
    firstPassageBound params x =
      ((x.aoiR : ℝ) - 1 / 2 + params.ω * (params.eS + params.eT)) / (1 - params.p) +
        (1 + params.p) / (2 * (1 - params.p) ^ 2) := by
  have hq : 1 - params.p ≠ 0 := sub_ne_zero.mpr params.hp1.ne'
  rw [firstPassageBound_apply params x]; field_simp; ring

private lemma one_sub_mul_geom_sum (a : ℝ) (N : ℕ) :
    (1 - a) * ∑ k ∈ Finset.range N, a ^ k = 1 - a ^ N := by
  induction N with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma geom_partial_sum_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, a ^ k ≤ 1 / (1 - a) := by
  rw [le_div_iff₀ (sub_pos.mpr ha1), mul_comm, one_sub_mul_geom_sum]
  linarith [pow_nonneg ha0 N]

private lemma linear_geom_partial_sum_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * a ^ k ≤ a / (1 - a) ^ 2 := by
  have hmul : (1 - a) * ∑ k ∈ Finset.range N, (k : ℝ) * a ^ k =
      a * (∑ k ∈ Finset.range N, a ^ k) - (N : ℝ) * a ^ N := by
    induction N with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have ha1_pos : 0 < 1 - a := sub_pos.mpr ha1; have hq : 1 - a ≠ 0 := ha1_pos.ne'
  have hgeom := geom_partial_sum_le ha0 ha1 N
  have htail : 0 ≤ (N : ℝ) * a ^ N := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg ha0 N)
  have hle : (1 - a) * ∑ k ∈ Finset.range N, (k : ℝ) * a ^ k ≤ a * (1 / (1 - a)) := by nlinarith
  rw [le_div_iff₀ (pow_pos ha1_pos 2)]
  calc (∑ k ∈ Finset.range N, (k : ℝ) * a ^ k) * (1 - a) ^ 2
      = ((1 - a) * ∑ k ∈ Finset.range N, (k : ℝ) * a ^ k) * (1 - a) := by ring
    _ ≤ (a * (1 / (1 - a))) * (1 - a) := mul_le_mul_of_nonneg_right hle ha1_pos.le
    _ = a := by field_simp

private lemma tendsto_nat_mul_pow_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * a ^ N) Filter.atTop (nhds 0) := by
  have hnorm : ‖a‖ < 1 := by rw [Real.norm_of_nonneg ha0]; exact ha1
  simpa only [pow_one] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero

private lemma optDiscValExt_sub_init_one_step (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (i j : ℕ) :
    optDiscValExt params α i j - optDiscValExt params α 1 1 +
        (1 - α) * optDiscValExt params α 1 1 ≤
      (j : ℝ) + params.ω * (params.eS + params.eT) +
        α * params.p * (optDiscValExt params α 1 (j + 1) - optDiscValExt params α 1 1) := by
  have hbell := (optDiscValExt_bellman params hα0 hα1 i j).le.trans
    (argMin4_le (qVal4Ext params α (optDiscValExt params α) i j) .senseTransmit)
  simp only [qVal4Ext_senseTransmit] at hbell; linarith

/-- Sennott Condition (3): `h_α(x) ≤ M_x` uniformly for all `α ∈ [0, 1)` and `x ∈ \mathcal{A}`. -/
theorem relDiscVal_le_firstPassageBound (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (x : AoIState) :
    relDiscVal params α x ≤ firstPassageBound params x := by
  set hExt : ℕ → ℕ → ℝ := fun i j ↦ optDiscValExt params α i j - optDiscValExt params α 1 1
  set C := params.ω * (params.eS + params.eT)
  have hinit_nonneg : 0 ≤ optDiscValExt params α 1 1 :=
    optDiscVal_nonneg params hα0 hα1 AoIState.init
  have h1_step : ∀ {i j : ℕ}, 1 ≤ i → 1 ≤ j →
      hExt i j ≤ (j : ℝ) + C + params.p * hExt 1 (j + 1) := by
    intro i j _ _
    have hsub := optDiscValExt_sub_init_one_step params hα0 hα1 i j
    have hinit : 0 ≤ (1 - α) * optDiscValExt params α 1 1 :=
      mul_nonneg (sub_nonneg.mpr hα1.le) hinit_nonneg
    have hh1 : 0 ≤ hExt 1 (j + 1) :=
      sub_nonneg.mpr (optDiscValExt_le_of_le params hα0 hα1 le_rfl (by omega))
    have hap : α * params.p * hExt 1 (j + 1) ≤ params.p * hExt 1 (j + 1) := by
      rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg params.hp0.le hh1) hα1.le
    dsimp only [hExt, C] at hsub ⊢; linarith
  have hN_step : ∀ N : ℕ, hExt x.aoiT x.aoiR ≤
      (∑ k ∈ Finset.range (N + 1), params.p ^ k * (((x.aoiR : ℝ) + k) + C)) +
        params.p ^ (N + 1) * hExt 1 (x.aoiR + (N + 1)) := by
    intro N; induction N with
    | zero => simpa using h1_step x.one_le_aoiT x.one_le_aoiR
    | succ m ih =>
      have hmul := mul_le_mul_of_nonneg_left
        (h1_step (i := 1) (j := x.aoiR + (m + 1)) le_rfl (by omega))
        (pow_nonneg params.hp0.le (m + 1))
      rw [Finset.sum_range_succ (fun k ↦ params.p ^ k * (((x.aoiR : ℝ) + k) + C)) (m + 1)]
      have halg : params.p ^ (m + 1) * (((x.aoiR + (m + 1) : ℕ) : ℝ) + C +
          params.p * hExt 1 (x.aoiR + (m + 1) + 1)) =
          params.p ^ (m + 1) * (((x.aoiR : ℝ) + (m + 1 : ℕ)) + C) +
            params.p ^ (m + 2) * hExt 1 (x.aoiR + (m + 2)) := by
        rw [show x.aoiR + (m + 2) = x.aoiR + (m + 1) + 1 by omega]; push_cast; ring
      linarith
  have hsum_le : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, params.p ^ k * (((x.aoiR : ℝ) + k) + C) ≤
        firstPassageBound params x := fun M ↦ by
    have hsplit : (∑ k ∈ Finset.range M, params.p ^ k * (((x.aoiR : ℝ) + k) + C)) =
        ((x.aoiR : ℝ) + C) * (∑ k ∈ Finset.range M, params.p ^ k) +
          ∑ k ∈ Finset.range M, (k : ℝ) * params.p ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hxC : 0 ≤ (x.aoiR : ℝ) + C := by
      have hC : 0 ≤ C := mul_nonneg params.hω.le (add_nonneg params.heS params.heT.le)
      linarith [Nat.cast_nonneg (α := ℝ) x.aoiR]
    have h1 := mul_le_mul_of_nonneg_left (geom_partial_sum_le params.hp0.le params.hp1 M) hxC
    have h2 := linear_geom_partial_sum_le params.hp0.le params.hp1 M
    have hid : ((x.aoiR : ℝ) + C) * (1 / (1 - params.p)) + params.p / (1 - params.p) ^ 2 =
        firstPassageBound params x := by rw [firstPassageBound_apply]; dsimp [C]; ring
    linarith
  have htail_lim : Filter.Tendsto
      (fun N : ℕ ↦ params.p ^ (N + 1) * hExt 1 (x.aoiR + (N + 1))) Filter.atTop (nhds 0) := by
    set A := (1 / (1 - α)) * ((x.aoiR : ℝ) + 1 + C + α / (1 - α)); set B := 1 / (1 - α)
    have hnonneg : ∀ N : ℕ, 0 ≤ params.p ^ (N + 1) * hExt 1 (x.aoiR + (N + 1)) := fun N ↦
      mul_nonneg (pow_nonneg params.hp0.le (N + 1))
        (sub_nonneg.mpr (optDiscValExt_le_of_le params hα0 hα1 le_rfl (by omega)))
    have hupper : ∀ N : ℕ, params.p ^ (N + 1) * hExt 1 (x.aoiR + (N + 1)) ≤
        A * params.p ^ (N + 1) + B * ((N : ℝ) * params.p ^ (N + 1)) := fun N ↦ by
      set yN : AoIState := ⟨1, x.aoiR + (N + 1), le_rfl, by omega⟩
      have hyN : hExt 1 (x.aoiR + (N + 1)) ≤ optDiscVal params α yN := by
        change optDiscVal params α yN - optDiscValExt params α 1 1 ≤ optDiscVal params α yN
        linarith
      have hdisc : optDiscVal params α yN ≤ A + B * (N : ℝ) :=
        (optDiscVal_le params hα0 hα1 yN).trans_eq (by
          simp only [yN, Nat.cast_add, Nat.cast_one]; dsimp [A, B, C]; ring)
      linarith [mul_le_mul_of_nonneg_left (hyN.trans hdisc) (pow_nonneg params.hp0.le (N + 1))]
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one params.hp0.le params.hp1).comp
      (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) * params.p ^ (N + 1))
        Filter.atTop (nhds 0) := by
      rw [show (fun N : ℕ ↦ (N : ℝ) * params.p ^ (N + 1)) =
          fun N : ℕ ↦ params.p * ((N : ℝ) * params.p ^ N) by ext N; ring]
      simpa using (tendsto_nat_mul_pow_zero params.hp0.le params.hp1).const_mul params.p
    exact squeeze_zero hnonneg hupper (by simpa using (h1.const_mul A).add (h2.const_mul B))
  have hbound_lim : Filter.Tendsto
      (fun N : ℕ ↦ firstPassageBound params x + params.p ^ (N + 1) * hExt 1 (x.aoiR + (N + 1)))
      Filter.atTop (nhds (firstPassageBound params x)) := by
    simpa only [add_zero] using tendsto_const_nhds.add htail_lim
  rw [relDiscVal_apply, optDiscVal_def, optDiscVal_def, AoIState.init_aoiT, AoIState.init_aoiR]
  exact ge_of_tendsto hbound_lim
    (Filter.Eventually.of_forall fun N ↦ by linarith [hN_step N, hsum_le (N + 1)])

/-- Uniform boundedness of `(1 - α) J_α(1, 1)` on `[0, M_{(1,1)}]` for all `α ∈ [0, 1)`. -/
theorem one_sub_mul_optDiscVal_init_le (params : StatusUpdateParams) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 ≤ (1 - α) * optDiscVal params α AoIState.init ∧
      (1 - α) * optDiscVal params α AoIState.init ≤ firstPassageBound params AoIState.init := by
  refine ⟨mul_nonneg (sub_nonneg.mpr hα1.le) (optDiscVal_nonneg params hα0 hα1 AoIState.init), ?_⟩
  have hstep := optDiscValExt_sub_init_one_step params hα0 hα1 1 1
  simp only [sub_self, Nat.cast_one, zero_add] at hstep
  set y2 : AoIState := ⟨1, 2, le_rfl, by omega⟩
  have hap : α * params.p * (optDiscValExt params α 1 2 - optDiscValExt params α 1 1) ≤
      params.p * firstPassageBound params y2 := by
    change α * params.p * relDiscVal params α y2 ≤ params.p * firstPassageBound params y2
    have h1 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left params.hp0.le hα1.le)
      (relDiscVal_nonneg params hα0 hα1 y2)
    exact h1.trans (mul_le_mul_of_nonneg_left (relDiscVal_le_firstPassageBound params hα0 hα1 y2)
      params.hp0.le)
  have hq : 1 - params.p ≠ 0 := sub_ne_zero.mpr params.hp1.ne'
  have hid : 1 + params.ω * (params.eS + params.eT) + params.p * firstPassageBound params y2 =
      firstPassageBound params AoIState.init := by
    simp only [firstPassageBound_apply, y2, AoIState.init_aoiR, Nat.cast_ofNat, Nat.cast_one]
    field_simp; ring
  rw [optDiscVal_def, AoIState.init_aoiT, AoIState.init_aoiR]; linarith

/-! ### Elementary Abelian-Cesàro Inequality -/

/-- Elementary Abelian-Cesàro inequality: for any nonnegative sequence `c` whose Cesàro means
eventually lie at most `L`, the normalized Abel sums `(1 - δ n) ∑' k, δ n ^ k * c k` are
eventually at most `L + ε` as `δ n → 1⁻`. -/
theorem abelian_limsup_le (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ1 : ∀ n, δ n < 1)
    (hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 1))
    (hsum : ∀ n, Summable (fun k ↦ δ n ^ k * c k))
    (L : ℝ) (hL : ∀ᶠ K in Filter.atTop, (∑ k ∈ Finset.range K, c k) / K ≤ L) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, (1 - δ n) * (∑' k : ℕ, δ n ^ k * c k) ≤ L + ε := by
  set S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, c k
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hL; set K₀ := max K₁ 1
  have hS_nonneg : ∀ m, 0 ≤ S m := fun m ↦ Finset.sum_nonneg fun k _ ↦ hc k
  have hL_nonneg : 0 ≤ L := by
    have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
    exact (div_nonneg (hS_nonneg K₀) hK₀_pos.le).trans (hK₁ K₀ (le_max_left K₁ 1))
  have hS_bound : ∀ k : ℕ, S (k + 1) ≤ S K₀ + L * ((k : ℝ) + 1) := fun k ↦ by
    by_cases hk : k + 1 ≤ K₀
    · have hmono := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ ↦ hc j
      linarith [mul_nonneg hL_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    · have hmul : S (k + 1) ≤ L * ((k + 1 : ℕ) : ℝ) :=
        (div_le_iff₀ (by positivity)).mp (hK₁ (k + 1) (by omega))
      push_cast at hmul; linarith [hS_nonneg K₀]
  have h_sbp : ∀ a : ℝ, ∀ M : ℕ, (∑ k ∈ Finset.range (M + 1), a ^ k * c k) =
      a ^ M * S (M + 1) + (1 - a) * ∑ k ∈ Finset.range M, a ^ k * S (k + 1) := by
    intro a M; induction M with
    | zero => simp [S]
    | succ m ih =>
      rw [Finset.sum_range_succ (fun k ↦ a ^ k * c k) (m + 1), ih,
        Finset.sum_range_succ (fun k ↦ a ^ k * S (k + 1)) m,
        show S (m + 2) = S (m + 1) + c (m + 1) by simp [S, Finset.sum_range_succ]]; ring
  have h_lin_le : ∀ {a : ℝ}, 0 ≤ a → a < 1 → ∀ M : ℕ,
      (1 - a) * ∑ k ∈ Finset.range M, ((k : ℝ) + 1) * a ^ k ≤ 1 / (1 - a) := by
    intro a ha0 ha1 M
    have hid : (1 - a) * ∑ k ∈ Finset.range M, ((k : ℝ) + 1) * a ^ k =
        (∑ k ∈ Finset.range (M + 1), a ^ k) - ((M : ℝ) + 1) * a ^ M := by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ (fun k ↦ ((k : ℝ) + 1) * a ^ k) m, mul_add, ih,
          Finset.sum_range_succ (fun k ↦ a ^ k) (m + 1)]; push_cast; ring
    have hgeom := geom_partial_sum_le ha0 ha1 (M + 1)
    have htail : 0 ≤ ((M : ℝ) + 1) * a ^ M := mul_nonneg (by positivity) (pow_nonneg ha0 M)
    linarith
  have h_sumS_le : ∀ {a : ℝ}, 0 ≤ a → a < 1 → ∀ M : ℕ,
      (1 - a) * ∑ k ∈ Finset.range M, a ^ k * S (k + 1) ≤ S K₀ + L / (1 - a) := by
    intro a ha0 ha1 M
    have hsum1 : ∑ k ∈ Finset.range M, a ^ k * S (k + 1) ≤ S K₀ * (∑ k ∈ Finset.range M, a ^ k) +
        L * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * a ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by nlinarith [hS_bound k, pow_nonneg ha0 k]
    have hgeomM : (1 - a) * ∑ k ∈ Finset.range M, a ^ k ≤ 1 := by
      rw [one_sub_mul_geom_sum]; linarith [pow_nonneg ha0 M]
    have h1 := mul_le_mul_of_nonneg_left hsum1 (sub_nonneg.mpr ha1.le)
    have h2 := mul_le_mul_of_nonneg_left hgeomM (hS_nonneg K₀)
    have h3 := mul_le_mul_of_nonneg_left (h_lin_le ha0 ha1 M) hL_nonneg
    have h4 : L * (1 / (1 - a)) = L / (1 - a) := by ring
    linarith
  have h_step : ∀ n : ℕ, (1 - δ n) * (∑' k : ℕ, δ n ^ k * c k) ≤ (1 - δ n) * S K₀ + L := by
    intro n; set a := δ n; have ha0 := hδ0 n; have ha1 := hδ1 n
    have hlim_sum : Filter.Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1), a ^ k * c k)
        Filter.atTop (nhds (∑' k : ℕ, a ^ k * c k)) :=
      (hsum n).hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have hdom : Filter.Tendsto (fun M : ℕ ↦ (S K₀ + L) * a ^ M + L * ((M : ℝ) * a ^ M))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).const_mul (S K₀ + L)).add
        ((tendsto_nat_mul_pow_zero ha0 ha1).const_mul L)
    have hlim_tail : Filter.Tendsto (fun M : ℕ ↦ a ^ M * S (M + 1)) Filter.atTop (nhds 0) :=
      squeeze_zero (fun M ↦ mul_nonneg (pow_nonneg ha0 M) (hS_nonneg (M + 1)))
        (fun M ↦ by
          have h1 := mul_le_mul_of_nonneg_left (hS_bound M) (pow_nonneg ha0 M); linarith)
        hdom
    have htsum_le : ∑' k : ℕ, a ^ k * c k ≤ S K₀ + L / (1 - a) :=
      le_of_tendsto_of_tendsto hlim_sum (by simpa using hlim_tail.add tendsto_const_nhds)
        (Filter.Eventually.of_forall fun M ↦ by linarith [h_sbp a M, h_sumS_le ha0 ha1 M])
    have ha1_pos : 0 < 1 - a := sub_pos.mpr ha1; have hne : 1 - a ≠ 0 := ha1_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left htsum_le ha1_pos.le
    rwa [show (1 - a) * (S K₀ + L / (1 - a)) = (1 - a) * S K₀ + L by field_simp] at hmul
  intro ε hε
  have hlim_err : Filter.Tendsto (fun n : ℕ ↦ (1 - δ n) * S K₀) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).mul_const (S K₀)
  filter_upwards [hlim_err.eventually (gt_mem_nhds hε)] with n hn; linarith [h_step n]

/-! ### Vanishing-Discount Convergence and Average-Cost Optimality -/

private lemma stateDistAt_toReal_sum (d : PMF AoIState) :
    Summable (fun x : AoIState ↦ (d x).toReal) ∧ ∑' x : AoIState, (d x).toReal = 1 :=
  ⟨ENNReal.summable_toReal (by rw [d.tsum_coe]; exact ENNReal.one_ne_top),
    by rw [← ENNReal.tsum_toReal_eq d.apply_ne_top, d.tsum_coe, ENNReal.toReal_one]⟩

private lemma summable_stateDistAt_mul_of_bdd {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) (f : AoIState → ℝ) {M : ℝ}
    (hM : ∀ x : AoIState, stateDistAt p hp0 hp1 π x₀ k x ≠ 0 → |f x| ≤ M) :
    Summable (fun x : AoIState ↦ (stateDistAt p hp0 hp1 π x₀ k x).toReal * f x) := by
  set d := stateDistAt p hp0 hp1 π x₀ k
  refine Summable.of_norm_bounded ((stateDistAt_toReal_sum d).1.mul_left M) fun x ↦ ?_
  by_cases hx : d x = 0
  · simp [hx]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm M _]
    exact mul_le_mul_of_nonneg_left (hM x hx) ENNReal.toReal_nonneg

private lemma summable_stateDistAt_aoiR (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π : MarkovPolicy) (x₀ : AoIState) (k : ℕ) :
    Summable (fun x : AoIState ↦ (stateDistAt p hp0 hp1 π x₀ k x).toReal * (x.aoiR : ℝ)) :=
  summable_stateDistAt_mul_of_bdd π x₀ k (fun x ↦ (x.aoiR : ℝ)) (M := (x₀.aoiR + k : ℝ))
    fun x hx ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast stateDistAt_support_aoiR_le hx

private lemma tsum_stateDistAt_det_succ {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (μ : DeterministicPolicy) (x₀ : AoIState) (m : ℕ) (f : AoIState → ℝ) {M : ℝ}
    (hM : ∀ x' : AoIState, stateDistAt p hp0 hp1 μ.toMarkov x₀ (m + 1) x' ≠ 0 → |f x'| ≤ M) :
    (∑' x' : AoIState, (stateDistAt p hp0 hp1 μ.toMarkov x₀ (m + 1) x').toReal * f x') =
      ∑' x : AoIState, (stateDistAt p hp0 hp1 μ.toMarkov x₀ m x).toReal *
        ∑' x' : AoIState, (transitionPMF p hp0 hp1 x (μ x) x').toReal * f x' := by
  set d := stateDistAt p hp0 hp1 μ.toMarkov x₀ m
  rw [stateDistAt_succ, tsum_pmfBind_toReal_mul_of_bdd d
    (fun x ↦ (μ.toMarkov m x).bind (transitionPMF p hp0 hp1 x)) f (M := M)]
  · refine tsum_congr fun x ↦ ?_; congr 1; simp [PMF.pure_bind]
  · intro x x' hx hx'; refine hM x' fun hzero ↦ ?_
    rw [stateDistAt_succ, PMF.bind_apply] at hzero
    rcases mul_eq_zero.mp ((tsum_eq_zero_iff.mp hzero) x) with h1 | h2
    · exact hx h1
    · exact hx' h2

private lemma avg_aoir_bound_of_pointwise_limit (params : StatusUpdateParams)
    (δ : ℕ → ℝ) (hδ0 : ∀ r, 0 ≤ δ r) (hδ1 : ∀ r, δ r < 1)
    (hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 1)) (μ : DeterministicPolicy)
    (hμ_lim : ∀ x : AoIState, ∃ N : ℕ, ∀ r ≥ N, optDiscPolicy params (δ r) x = μ x)
    (hμ_ne : ∀ x : AoIState, μ x ≠ .senseOnly) :
    ∃ K₀ : ℕ, ∀ x₀ : AoIState, ∀ k : ℕ,
      stageExpectedAoIR params.p params.hp0.le params.hp1.le μ.toMarkov x₀ k ≤
        (x₀.aoiR : ℝ) + ((K₀ : ℝ) + 1) / (1 - params.p) := by
  obtain ⟨K₀_raw, hK₀_raw⟩ :=
    exists_nat_gt (2 * (params.ω * (params.eS + params.eT)) / (1 - params.p))
  set K₀ := max K₀_raw 1; have hK₀_pos : (0 : ℝ) < 1 - params.p := sub_pos.mpr params.hp1
  have hK₀_gt : 2 * (params.ω * (params.eS + params.eT)) < (1 - params.p) * (K₀ : ℝ) := by
    have hle : (K₀_raw : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast le_max_left K₀_raw 1
    rw [div_lt_iff₀ hK₀_pos, mul_comm] at hK₀_raw; nlinarith
  have h_one_step : ∀ x : AoIState, (∑' x' : AoIState,
      (transitionPMF params.p params.hp0.le params.hp1.le x (μ x) x').toReal * (x'.aoiR : ℝ)) ≤
      params.p * (x.aoiR : ℝ) + ((K₀ : ℝ) + 1) := fun x ↦ by
    rw [tsum_transitionPMF_toReal_mul]
    by_cases hxR : x.aoiR < K₀
    · have hbd (b : Bool) : ((x.ofNextSlotAges (μ x).sense (μ x).transmit b).aoiR : ℝ) ≤ K₀ := by
        exact_mod_cast (x.ofNextSlotAges_aoiR_le _ _ b).trans hxR
      nlinarith [hbd true, hbd false, params.hp0.le, sub_nonneg.mpr params.hp1.le,
        Nat.cast_nonneg (α := ℝ) x.aoiR]
    · have hxR_ge : K₀ ≤ x.aoiR := Nat.not_lt.mp hxR
      obtain ⟨N₁, hN₁⟩ := hμ_lim x
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (hδ_lim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      set r := max N₁ N₂
      have hr_policy : optDiscPolicy params (δ r) x = μ x := hN₁ r (le_max_left N₁ N₂)
      have hr_half : (1 / 2 : ℝ) ≤ δ r := hN₂ r (le_max_right N₁ N₂)
      have hr0 := hδ0 r; have hr1 := hδ1 r; set J := optDiscValExt params (δ r)
      have hfun : qVal4 params (δ r) (optDiscVal params (δ r)) x =
          qVal4Ext params (δ r) J x.aoiT x.aoiR := funext (qVal4_eq_qVal4Ext params (δ r) J x)
      have hne_sleep : μ x ≠ .sleep := fun hsleep ↦ by
        have hbell := (argMin4_le (qVal4 params (δ r) (optDiscVal params (δ r)) x)
          .senseTransmit).trans_eq' (congrArg _ (hr_policy.trans hsleep))
        rw [hfun] at hbell; simp only [qVal4Ext_sleep, qVal4Ext_senseTransmit] at hbell
        have hi_le := optDiscValExt_le_of_le params hr0 hr1 (i₁ := 1) (i₂ := x.aoiT + 1)
          (j₁ := x.aoiR + 1) (j₂ := x.aoiR + 1) (by omega) le_rfl
        have hj_le := nat_cast_le_optDiscValExt_sub params hr0 hr1 1 x.aoiR
        have hxR_cast : (K₀ : ℝ) ≤ (x.aoiR : ℝ) := by exact_mod_cast hxR_ge
        have hp1 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp1.le
        have hstep1 : (1 - params.p) * (K₀ : ℝ) ≤ J (x.aoiT + 1) (x.aoiR + 1) -
            params.p * J 1 (x.aoiR + 1) - (1 - params.p) * J 1 1 := by nlinarith
        have hq : δ r * (J (x.aoiT + 1) (x.aoiR + 1) -
            params.p * J 1 (x.aoiR + 1) - (1 - params.p) * J 1 1) ≤
            params.ω * (params.eT + params.eS) := by linarith
        linarith [mul_le_mul hr_half hstep1 (mul_nonneg hK₀_pos.le (Nat.cast_nonneg _))
          (by linarith)]
      have hne_retx : K₀ ≤ x.aoiT → μ x ≠ .retransmit := fun hxT_ge hretx ↦ by
        have hbell := (argMin4_le (qVal4 params (δ r) (optDiscVal params (δ r)) x)
          .senseTransmit).trans_eq' (congrArg _ (hr_policy.trans hretx))
        rw [hfun] at hbell; simp only [qVal4Ext_retransmit, qVal4Ext_senseTransmit] at hbell
        have hi_le1 := optDiscValExt_le_of_le params hr0 hr1 (i₁ := 1) (i₂ := x.aoiT + 1)
          (j₁ := x.aoiR + 1) (j₂ := x.aoiR + 1) (by omega) le_rfl
        have hi_le2 := optDiscValExt_le_of_le params hr0 hr1 (i₁ := 1) (i₂ := x.aoiT + 1)
          (j₁ := x.aoiT + 1) (j₂ := x.aoiT + 1) (by omega) le_rfl
        have hj_le := nat_cast_le_optDiscValExt_sub params hr0 hr1 1 x.aoiT
        have hxT_cast : (K₀ : ℝ) ≤ (x.aoiT : ℝ) := by exact_mod_cast hxT_ge
        have hp0 := params.hp0.le; have hp1 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp1.le
        have hωT : 0 ≤ params.ω * params.eT := mul_nonneg params.hω.le params.heT.le
        have hstep1 : (1 - params.p) * (K₀ : ℝ) ≤
            params.p * (J (x.aoiT + 1) (x.aoiR + 1) - J 1 (x.aoiR + 1)) +
              (1 - params.p) * (J (x.aoiT + 1) (x.aoiT + 1) - J 1 1) := by nlinarith
        have hq : δ r * (params.p * (J (x.aoiT + 1) (x.aoiR + 1) - J 1 (x.aoiR + 1)) +
            (1 - params.p) * (J (x.aoiT + 1) (x.aoiT + 1) - J 1 1)) ≤
            params.ω * params.eS := by linarith
        linarith [mul_le_mul hr_half hstep1 (mul_nonneg hK₀_pos.le (Nat.cast_nonneg _))
          (by linarith)]
      have hK₀_one : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast le_max_right K₀_raw 1
      have hp0 := params.hp0.le; have hp1 : 0 ≤ 1 - params.p := sub_nonneg.mpr params.hp1.le
      cases hu : μ x with
      | sleep => exact absurd hu hne_sleep
      | senseOnly => exact absurd hu (hμ_ne x)
      | senseTransmit =>
        simp only [StatusUpdateAction.sense_senseTransmit,
          StatusUpdateAction.transmit_senseTransmit, AoIState.ofNextSlotAges_senseTransmit_succ,
          AoIState.ofNextSlotAges_senseTransmit_fail, AoIState.init_aoiR,
          AoIState.stepSenseOnly_aoiR, Nat.cast_one, Nat.cast_add]; nlinarith
      | retransmit =>
        have hsucc_le : (x.aoiT : ℝ) + 1 ≤ (K₀ : ℝ) := by
          exact_mod_cast (by by_contra hnot; exact hne_retx (Nat.not_lt.mp hnot) hu : x.aoiT < K₀)
        simp only [StatusUpdateAction.sense_retransmit, StatusUpdateAction.transmit_retransmit,
          AoIState.ofNextSlotAges_retransmit_succ, AoIState.ofNextSlotAges_retransmit_fail,
          AoIState.stepRetransmitSucc_aoiR, AoIState.stepSleep_aoiR, Nat.cast_add, Nat.cast_one]
        nlinarith
  refine ⟨K₀, fun x₀ k ↦ ?_⟩
  induction k with
  | zero =>
    rw [stageExpectedAoIR_def, stateDistAt_zero]; classical
    have hrew : (fun x : AoIState ↦ (PMF.pure x₀ x).toReal * (x.aoiR : ℝ)) =
        fun x ↦ if x = x₀ then (x₀.aoiR : ℝ) else 0 := by
      ext x; rw [PMF.pure_apply]; split_ifs with h <;> simp [h]
    rw [hrew, tsum_ite_eq]
    linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (K₀ : ℝ) + 1) (sub_nonneg.mpr params.hp1.le)]
  | succ m ih =>
    set d := stateDistAt params.p params.hp0.le params.hp1.le μ.toMarkov x₀ m
    obtain ⟨hd_sum, hd_tsum⟩ := stateDistAt_toReal_sum d
    have hnext : stageExpectedAoIR params.p params.hp0.le params.hp1.le μ.toMarkov x₀ (m + 1) =
        ∑' x : AoIState, (d x).toReal * ∑' x' : AoIState,
          (transitionPMF params.p params.hp0.le params.hp1.le x (μ x) x').toReal *
            (x'.aoiR : ℝ) := by
      rw [stageExpectedAoIR_def]
      exact tsum_stateDistAt_det_succ μ x₀ m (fun x' ↦ (x'.aoiR : ℝ))
        (M := (x₀.aoiR + (m + 1) : ℝ)) fun x' hx' ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast stateDistAt_support_aoiR_le hx'
    have hsum_L : Summable (fun x : AoIState ↦ (d x).toReal * ∑' x' : AoIState,
        (transitionPMF params.p params.hp0.le params.hp1.le x (μ x) x').toReal *
          (x'.aoiR : ℝ)) := by
      refine summable_stateDistAt_mul_of_bdd μ.toMarkov x₀ m _ (M := (x₀.aoiR + (m + 1) : ℝ))
        fun x hx ↦ ?_
      have hnn : 0 ≤ ∑' x' : AoIState,
          (transitionPMF params.p params.hp0.le params.hp1.le x (μ x) x').toReal *
            (x'.aoiR : ℝ) :=
        tsum_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      have hbd (b : Bool) : ((x.ofNextSlotAges (μ x).sense (μ x).transmit b).aoiR : ℝ) ≤
          (x₀.aoiR + (m + 1) : ℝ) := by
        exact_mod_cast (x.ofNextSlotAges_aoiR_le _ _ b).trans
          (Nat.add_le_add_right (stateDistAt_support_aoiR_le hx) 1)
      rw [abs_of_nonneg hnn, tsum_transitionPMF_toReal_mul]
      nlinarith [hbd true, hbd false, params.hp0.le, sub_nonneg.mpr params.hp1.le]
    have hsum_aoir :=
      summable_stateDistAt_aoiR params.p params.hp0.le params.hp1.le μ.toMarkov x₀ m
    have hR_eq : (fun x : AoIState ↦
        (d x).toReal * (params.p * (x.aoiR : ℝ) + ((K₀ : ℝ) + 1))) =
        fun x ↦ params.p * ((d x).toReal * (x.aoiR : ℝ)) + ((K₀ : ℝ) + 1) * (d x).toReal := by
      ext x; ring
    have hts := Summable.tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_left (h_one_step x) ENNReal.toReal_nonneg) hsum_L
      (hR_eq ▸ (hsum_aoir.mul_left params.p).add (hd_sum.mul_left ((K₀ : ℝ) + 1)))
    rw [hR_eq, Summable.tsum_add (hsum_aoir.mul_left params.p) (hd_sum.mul_left ((K₀ : ℝ) + 1)),
      tsum_mul_left, tsum_mul_left, hd_tsum, mul_one, ← stageExpectedAoIR_def, ← hnext] at hts
    have hq : 1 - params.p ≠ 0 := hK₀_pos.ne'
    have hcalc : params.p * ((x₀.aoiR : ℝ) + ((K₀ : ℝ) + 1) / (1 - params.p)) + ((K₀ : ℝ) + 1) =
        (x₀.aoiR : ℝ) - (1 - params.p) * (x₀.aoiR : ℝ) + ((K₀ : ℝ) + 1) / (1 - params.p) := by
      field_simp; ring
    nlinarith [params.hp0.le, params.hp1, Nat.cast_nonneg (α := ℝ) x₀.aoiR]

private lemma hasAvgCost_of_poisson_eq (params : StatusUpdateParams)
    (μ : DeterministicPolicy) (gStar : ℝ) (h : AoIState → ℝ)
    (hh_nonneg : ∀ x, 0 ≤ h x) (hh_le : ∀ x, h x ≤ firstPassageBound params x)
    (hpoisson : ∀ x : AoIState, stageCost params x (μ x) + (∑' x' : AoIState,
      (transitionPMF params.p params.hp0.le params.hp1.le x (μ x) x').toReal * h x') =
      gStar + h x)
    (hA_bdd : ∃ K₀ : ℕ, ∀ x₀ : AoIState, ∀ k : ℕ,
      stageExpectedAoIR params.p params.hp0.le params.hp1.le μ.toMarkov x₀ k ≤
        (x₀.aoiR : ℝ) + ((K₀ : ℝ) + 1) / (1 - params.p)) :
    ∀ x₀ : AoIState, HasAvgCost params μ.toMarkov x₀ gStar := by
  obtain ⟨K₀, hK₀⟩ := hA_bdd; intro x₀
  set p := params.p; have hp0 := params.hp0.le; have hp1 := params.hp1.le; set π := μ.toMarkov
  set H : ℕ → ℝ := fun k ↦ ∑' x : AoIState, (stateDistAt p hp0 hp1 π x₀ k x).toReal * h x
  have hM_bound : ∀ k : ℕ, ∀ x : AoIState, stateDistAt p hp0 hp1 π x₀ k x ≠ 0 →
      |h x| ≤ ((x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT)) / (1 - p) +
        p / (1 - p) ^ 2 := fun k x hx ↦ by
    rw [abs_of_nonneg (hh_nonneg x)]; refine (hh_le x).trans ?_; rw [firstPassageBound_apply]
    have haoi : (x.aoiR : ℝ) ≤ (x₀.aoiR + k : ℝ) := by
      exact_mod_cast stateDistAt_support_aoiR_le hx
    gcongr
  have hsum_H (k : ℕ) :
      Summable (fun x : AoIState ↦ (stateDistAt p hp0 hp1 π x₀ k x).toReal * h x) :=
    summable_stateDistAt_mul_of_bdd π x₀ k h (hM_bound k)
  have hstep : ∀ k : ℕ, stageExpectedCost params π x₀ k + H (k + 1) = gStar + H k := fun k ↦ by
    set d := stateDistAt p hp0 hp1 π x₀ k; obtain ⟨hd_sum, hd_tsum⟩ := stateDistAt_toReal_sum d
    have hH_succ : H (k + 1) = ∑' x : AoIState, (d x).toReal *
        ∑' x' : AoIState, (transitionPMF p hp0 hp1 x (μ x) x').toReal * h x' :=
      tsum_stateDistAt_det_succ μ x₀ k h fun x' hx' ↦ by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hM_bound (k + 1) x' hx'
    have hcost_k : stageExpectedCost params π x₀ k =
        ∑' x : AoIState, (d x).toReal * stageCost params x (μ x) := by
      rw [stageExpectedCost_def]; refine tsum_congr fun x ↦ ?_; congr 1; classical
      have hrew : (fun u : StatusUpdateAction ↦ (π k x u).toReal * stageCost params x u) =
          fun u ↦ if u = μ x then stageCost params x (μ x) else 0 := by
        ext u; simp only [π, DeterministicPolicy.toMarkov_apply, PMF.pure_apply]
        split_ifs with h <;> simp [h]
      rw [hrew, tsum_ite_eq]
    have hsum_c : Summable (fun x : AoIState ↦ (d x).toReal * stageCost params x (μ x)) :=
      summable_stateDistAt_mul_of_bdd π x₀ k (fun x ↦ stageCost params x (μ x))
        (M := (x₀.aoiR + k : ℝ) + params.ω * (params.eS + params.eT)) fun x hx ↦ by
        rw [abs_of_nonneg (stageCost_nonneg params x (μ x))]
        have haoi : (x.aoiR : ℝ) ≤ (x₀.aoiR + k : ℝ) := by
          exact_mod_cast stateDistAt_support_aoiR_le hx
        linarith [stageCost_le params x (μ x)]
    have hmul_poisson : ∀ x : AoIState,
        (d x).toReal * stageCost params x (μ x) + (d x).toReal *
          ∑' x' : AoIState, (transitionPMF p hp0 hp1 x (μ x) x').toReal * h x' =
          gStar * (d x).toReal + (d x).toReal * h x := fun x ↦ by
      rw [← mul_add, hpoisson x]; ring
    have hsum_q : Summable (fun x : AoIState ↦ (d x).toReal *
        ∑' x' : AoIState, (transitionPMF p hp0 hp1 x (μ x) x').toReal * h x') := by
      rw [show (fun x : AoIState ↦ (d x).toReal *
            ∑' x' : AoIState, (transitionPMF p hp0 hp1 x (μ x) x').toReal * h x') =
          fun x ↦ (gStar * (d x).toReal + (d x).toReal * h x) -
            (d x).toReal * stageCost params x (μ x)
          from funext fun x ↦ by linarith [hmul_poisson x]]
      exact ((hd_sum.mul_left gStar).add (hsum_H k)).sub hsum_c
    rw [hcost_k, hH_succ, ← Summable.tsum_add hsum_c hsum_q, tsum_congr hmul_poisson,
      Summable.tsum_add (hd_sum.mul_left gStar) (hsum_H k), tsum_mul_left, hd_tsum, mul_one]
  have htel : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, stageExpectedCost params π x₀ k) + H K = (K : ℝ) * gStar + H 0 := by
    intro K; induction K with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; push_cast; linarith [ih, hstep m]
  set C₀ := params.ω * (params.eS + params.eT) / (1 - p) + p / (1 - p) ^ 2
  set Hmax := (1 / (1 - p)) * ((x₀.aoiR : ℝ) + ((K₀ : ℝ) + 1) / (1 - p)) + C₀
  have hH_bdd : ∀ k : ℕ, 0 ≤ H k ∧ H k ≤ Hmax := fun k ↦ by
    set d := stateDistAt p hp0 hp1 π x₀ k; obtain ⟨hd_sum, hd_tsum⟩ := stateDistAt_toReal_sum d
    refine ⟨tsum_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hh_nonneg x), ?_⟩
    have hpt : ∀ x : AoIState, (d x).toReal * h x ≤
        (1 / (1 - p)) * ((d x).toReal * (x.aoiR : ℝ)) + C₀ * (d x).toReal := fun x ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hh_le x) (ENNReal.toReal_nonneg : 0 ≤ (d x).toReal)
      rw [firstPassageBound_apply] at h1; refine h1.trans_eq ?_; dsimp [p, C₀]; ring
    have hsum_aoir := summable_stateDistAt_aoiR p hp0 hp1 π x₀ k
    have hts := Summable.tsum_le_tsum hpt
      (hsum_H k) ((hsum_aoir.mul_left (1 / (1 - p))).add (hd_sum.mul_left C₀))
    rw [Summable.tsum_add (hsum_aoir.mul_left (1 / (1 - p))) (hd_sum.mul_left C₀),
      tsum_mul_left, tsum_mul_left, hd_tsum, mul_one, ← stageExpectedAoIR_def] at hts
    have hAk := mul_le_mul_of_nonneg_left (hK₀ x₀ k)
      (one_div_nonneg.mpr (sub_nonneg.mpr params.hp1.le))
    linarith
  have hle_ev : ∀ᶠ K : ℕ in Filter.atTop, ‖finiteHorizonAvgCost params π x₀ K - gStar‖ ≤
      Hmax / (K : ℝ) := by
    rw [Filter.eventually_atTop]; refine ⟨1, fun K hK ↦ ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hdiff : finiteHorizonAvgCost params π x₀ K - gStar = (H 0 - H K) / (K : ℝ) := by
      have hfh : finiteHorizonAvgCost params π x₀ K =
          (∑ k ∈ Finset.range K, stageExpectedCost params π x₀ k) / K := rfl
      have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'; have htelK := htel K
      rw [hfh]; field_simp; linarith
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hK_pos]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hK_pos.le <;>
      linarith [(hH_bdd 0).1, (hH_bdd 0).2, (hH_bdd K).1, (hH_bdd K).2]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    norm_nonneg _) hle_ev (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))

/-- Vanishing-discount convergence and average-cost optimality (Proposition 2,
Appendix C, and Eq. (18) average-cost `.senseOnly` elimination): for any discount-factor
sequence `α n → 1⁻`, there exist a subsequence `α ∘ φ`, a stationary deterministic policy `μ`,
and an optimal average cost `gStar` such that `optDiscPolicy params (α (φ n)) → μ` pointwise,
`μ` never chooses `.senseOnly`, `μ` achieves average cost `gStar` from every initial state,
and `μ` minimizes `avgCostLimsup` (and every `HasAvgCost`) over all Markov policies. -/
theorem vanishing_discount_converges (params : StatusUpdateParams) (α : ℕ → ℝ)
    (hα0 : ∀ n, 0 ≤ α n) (hα1 : ∀ n, α n < 1)
    (hα_lim : Filter.Tendsto α Filter.atTop (nhds 1)) :
    ∃ (φ : ℕ → ℕ) (μ : DeterministicPolicy) (gStar : ℝ),
      StrictMono φ ∧
      (∀ x : AoIState, ∃ N : ℕ, ∀ n ≥ N, optDiscPolicy params (α (φ n)) x = μ x) ∧
      (∀ x : AoIState, μ x ≠ .senseOnly) ∧
      (∀ x₀ : AoIState, HasAvgCost params μ.toMarkov x₀ gStar) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState),
        avgCostLimsup params μ.toMarkov x₀ ≤ avgCostLimsup params π x₀) ∧
      (∀ (π : MarkovPolicy) (x₀ : AoIState) {c : ℝ}, HasAvgCost params π x₀ c → gStar ≤ c) := by
  let _instTop : TopologicalSpace StatusUpdateAction := ⊥
  let _instDisc : DiscreteTopology StatusUpdateAction := ⟨rfl⟩
  obtain ⟨μ, φ₀, hφ₀, hμ_lim⟩ := CompactSpace.tendsto_subseq (fun n ↦ optDiscPolicy params (α n))
  let B : Option AoIState → ℝ
    | none => firstPassageBound params AoIState.init
    | some x => firstPassageBound params x
  let F : ℕ → ∀ s : Option AoIState, Set.Icc (0 : ℝ) (B s) := fun n s ↦
    match s with
    | none => ⟨(1 - α (φ₀ n)) * optDiscVal params (α (φ₀ n)) AoIState.init,
        one_sub_mul_optDiscVal_init_le params (hα0 (φ₀ n)) (hα1 (φ₀ n))⟩
    | some x => ⟨relDiscVal params (α (φ₀ n)) x,
        relDiscVal_nonneg params (hα0 (φ₀ n)) (hα1 (φ₀ n)) x,
        relDiscVal_le_firstPassageBound params (hα0 (φ₀ n)) (hα1 (φ₀ n)) x⟩
  obtain ⟨yInf, ψ, hψ, hyInf_lim⟩ := CompactSpace.tendsto_subseq F
  set φ : ℕ → ℕ := φ₀ ∘ ψ; have hφ : StrictMono φ := hφ₀.comp hψ
  set δ : ℕ → ℝ := fun r ↦ α (φ r)
  have hδ0 : ∀ r, 0 ≤ δ r := fun r ↦ hα0 (φ r); have hδ1 : ∀ r, δ r < 1 := fun r ↦ hα1 (φ r)
  have hδ_lim : Filter.Tendsto δ Filter.atTop (nhds 1) := hα_lim.comp hφ.tendsto_atTop
  set gStar : ℝ := (yInf none).1; set h : AoIState → ℝ := fun x ↦ (yInf (some x)).1
  have hgStar_lim : Filter.Tendsto
      (fun r ↦ (1 - δ r) * optDiscVal params (δ r) AoIState.init) Filter.atTop (nhds gStar) :=
    tendsto_subtype_rng.mp (tendsto_pi_nhds.mp hyInf_lim none)
  have hh_lim : ∀ x : AoIState,
      Filter.Tendsto (fun r ↦ relDiscVal params (δ r) x) Filter.atTop (nhds (h x)) :=
    fun x ↦ tendsto_subtype_rng.mp (tendsto_pi_nhds.mp hyInf_lim (some x))
  have hμ_pt : ∀ x : AoIState, ∃ N : ℕ, ∀ n ≥ N, optDiscPolicy params (δ n) x = μ x := fun x ↦ by
    have hpt := tendsto_pi_nhds.mp hμ_lim x
    rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop] at hpt
    obtain ⟨N, hN⟩ := hpt; exact ⟨N, fun n hn ↦ hN (ψ n) (hn.trans (hψ.id_le n))⟩
  have hμ_ne : ∀ x : AoIState, μ x ≠ .senseOnly := fun x ↦ by
    obtain ⟨N, hN⟩ := hμ_pt x
    rw [← hN N le_rfl]; exact optDiscPolicy_ne_senseOnly params (hδ0 N) (hδ1 N) x
  have hpoisson : ∀ x : AoIState, stageCost params x (μ x) + (∑' x' : AoIState,
      (transitionPMF params.p params.hp0.le params.hp1.le x (μ x) x').toReal * h x') =
      gStar + h x := fun x ↦ by
    set xSucc := x.ofNextSlotAges (μ x).sense (μ x).transmit true
    set xFail := x.ofNextSlotAges (μ x).sense (μ x).transmit false
    obtain ⟨N, hN⟩ := hμ_pt x
    have heq_ev : ∀ᶠ r in Filter.atTop,
        relDiscVal params (δ r) x + (1 - δ r) * optDiscVal params (δ r) AoIState.init =
          stageCost params x (μ x) + δ r * ((1 - params.p) * relDiscVal params (δ r) xSucc +
            params.p * relDiscVal params (δ r) xFail) := by
      rw [Filter.eventually_atTop]; refine ⟨N, fun r hr ↦ ?_⟩
      have hbell := optDiscVal_bellman params (hδ0 r) (hδ1 r) x
      have hpol : argMin4 (qVal4 params (δ r) (optDiscVal params (δ r)) x) = μ x := hN r hr
      rw [hpol, qVal4_eq_explicit] at hbell; simp only [relDiscVal_apply]; linarith
    have hlim_R : Filter.Tendsto (fun r ↦ stageCost params x (μ x) + δ r *
        ((1 - params.p) * relDiscVal params (δ r) xSucc +
          params.p * relDiscVal params (δ r) xFail)) Filter.atTop
        (nhds (stageCost params x (μ x) + 1 * ((1 - params.p) * h xSucc + params.p * h xFail))) :=
      tendsto_const_nhds.add (hδ_lim.mul
        (((hh_lim xSucc).const_mul (1 - params.p)).add ((hh_lim xFail).const_mul params.p)))
    have hlim_eq := tendsto_nhds_unique (((hh_lim x).add hgStar_lim).congr' heq_ev) hlim_R
    rw [tsum_transitionPMF_toReal_mul]; dsimp only [xSucc, xFail] at hlim_eq; linarith
  have havg : ∀ x₀ : AoIState, HasAvgCost params μ.toMarkov x₀ gStar :=
    hasAvgCost_of_poisson_eq params μ gStar h (fun x ↦ (yInf (some x)).2.1)
      (fun x ↦ (yInf (some x)).2.2) hpoisson
      (avg_aoir_bound_of_pointwise_limit params δ hδ0 hδ1 hδ_lim μ hμ_pt hμ_ne)
  have hopt_limsup : ∀ (π : MarkovPolicy) (x₀ : AoIState),
      avgCostLimsup params μ.toMarkov x₀ ≤ avgCostLimsup params π x₀ := by
    intro π x₀; rw [avgCostLimsup_eq_ofReal_of_hasAvgCost params (havg x₀)]
    by_cases htop : avgCostLimsup params π x₀ = ⊤
    · rw [htop]; exact le_top
    · set L := (avgCostLimsup params π x₀).toReal; have hL_eq := (ENNReal.ofReal_toReal htop).symm
      rw [hL_eq]; refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      set η := ε / 2; have hη : 0 < η := half_pos hε
      have hLη_pos : 0 < L + η := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hη
      have hev_le : ∀ᶠ K in Filter.atTop,
          (∑ k ∈ Finset.range K, stageExpectedCost params π x₀ k) / K ≤ L + η := by
        have hlt : avgCostLimsup params π x₀ < ENNReal.ofReal (L + η) := by
          rw [hL_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hLη_pos).mpr (by linarith)
        filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with K hK
        exact ((ENNReal.ofReal_lt_ofReal_iff hLη_pos).mp hK).le
      have hab := abelian_limsup_le (stageExpectedCost params π x₀)
        (stageExpectedCost_nonneg params π x₀) δ hδ0 hδ1 hδ_lim
        (fun r ↦ summable_discountedCost params (hδ0 r) (hδ1 r) π x₀) (L + η) hev_le η hη
      have hdisc_le : ∀ᶠ r in Filter.atTop, (1 - δ r) * optDiscVal params (δ r) x₀ ≤ L + ε := by
        filter_upwards [hab] with r hr
        have h1 := mul_le_mul_of_nonneg_left
          (optDiscVal_le_discountedCost params (hδ0 r) (hδ1 r) π x₀) (sub_nonneg.mpr (hδ1 r).le)
        rw [discountedCost_def] at h1; dsimp only [η] at hr; linarith
      have hlim_init : Filter.Tendsto (fun r ↦ (1 - δ r) * optDiscVal params (δ r) x₀)
          Filter.atTop (nhds gStar) := by
        rw [show (fun r ↦ (1 - δ r) * optDiscVal params (δ r) x₀) =
            fun r ↦ (1 - δ r) * optDiscVal params (δ r) AoIState.init +
              (1 - δ r) * relDiscVal params (δ r) x₀ from by
            ext r; rw [relDiscVal_apply]; ring]
        simpa using hgStar_lim.add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).mul (hh_lim x₀))
      exact le_of_tendsto hlim_init hdisc_le
  have hopt_has : ∀ (π : MarkovPolicy) (x₀ : AoIState) {c : ℝ},
      HasAvgCost params π x₀ c → gStar ≤ c := fun π x₀ c hc ↦ by
    have hc_nonneg : 0 ≤ c := ge_of_tendsto hc
      (Filter.Eventually.of_forall (finiteHorizonAvgCost_nonneg params π x₀))
    have h1 := hopt_limsup π x₀
    rw [avgCostLimsup_eq_ofReal_of_hasAvgCost params (havg x₀),
      avgCostLimsup_eq_ofReal_of_hasAvgCost params hc] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hc_nonneg).mp h1
  exact ⟨φ, μ, gStar, hφ, hμ_pt, hμ_ne, havg, hopt_limsup, hopt_has⟩

end Papers.arxiv_2108_06007
