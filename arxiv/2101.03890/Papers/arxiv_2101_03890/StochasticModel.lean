module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Yang Hsiao, "The Ant on a Rubber Rope
   Paradox", arXiv:2101.03890 (v1), https://arxiv.org/abs/2101.03890. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2101_03890.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Stochastic Ant on a Rubber Rope: Lemma 2 and Theorem 1

This module formalizes the stochastic ant on a rubber rope model, Lemma 2 (almost sure
divergence of the fractional progress series), and Theorem 1 (almost sure finite arrival time at
the right endpoint of the rubber rope) from Ting-Yang Hsiao's paper.

## Main declarations

- `antSeriesPartialSum_tendsto_atTop_of_cesaro_tendsto`: pathwise block-averaging divergence
  criterion showing that if the Cesàro averages of `x` and `l` converge to `μ_X > 0` and
  `μ_L ≥ 0`, then `antSeriesPartialSum l₀ x l m → ∞` as `m → ∞`.
- `lemma2_partialSum_tendsto_atTop_of_integrable`: Lemma 2 (partial-sum divergence form under
  integrability of `X 0`), directly following the paper's Strong Law of Large Numbers proof.
- `lemma2_partialSum_tendsto_atTop`: Lemma 2 (partial-sum divergence form), proving that for
  positive i.i.d. step lengths `X` and positive i.i.d. integrable rope stretches `L`, the partial
  sums of `X_j / (l₀ + L_1 + ... + L_j)` diverge to `+∞` almost surely (even without assuming
  `Integrable (X 0) P`, via truncation at `1`).
- `lemma2_ennreal_tsum_eq_top`: Lemma 2 (`ℝ≥0∞` infinite series form), proving
  `∑' j, ENNReal.ofReal (X j ω / ropeLength l₀ (fun k ↦ L k ω) j) = ⊤` almost surely.
- `lemma2_not_summable`: Lemma 2 (non-summability form).
- `theorem1_arrivalTime_lt_top`: Theorem 1, proving that the arrival time
  `arrivalTime l₀ (fun j ↦ X j ω) (fun k ↦ L k ω)` is finite (`< ⊤`) almost surely.
- `theorem1_reaches_endpoint_ae`: Theorem 1 (existential arrival form), proving that the ant
  reaches the right endpoint in finite time almost surely.
- `stochasticModel_hypotheses_nonempty`: non-vacuity witness showing all joint hypotheses of
  Lemma 2 and Theorem 1 are simultaneously satisfied by genuinely non-constant i.i.d. random
  variables on an infinite product probability space.

## Source correspondence

- Source: `arXiv:2101.03890v1` (`main.tex`).
- Section 2, Lemma 2 (Equations `\eqref{eqn: l3}`, `\eqref{eqn: l1}`, `\eqref{eqn: l2}`):
  `antSeriesPartialSum_tendsto_atTop_of_cesaro_tendsto`,
  `lemma2_partialSum_tendsto_atTop_of_integrable`, `lemma2_partialSum_tendsto_atTop`,
  `lemma2_ennreal_tsum_eq_top`, `lemma2_not_summable`.
- Section 1 & Section 2, Theorem 1: `theorem1_arrivalTime_lt_top`,
  `theorem1_reaches_endpoint_ae`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_03890

open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

public section

private lemma sum_Icc_split (f : ℕ → ℝ) (a b : ℕ) :
    ∑ i ∈ Finset.Icc 1 (a + b), f i =
      ∑ i ∈ Finset.Icc 1 a, f i + ∑ i ∈ Finset.Icc (a + 1) (a + b), f i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, add_assoc]

private lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, f (k + 1) = ∑ i ∈ Finset.Icc 1 n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

/-- Equation `\eqref{eqn: l3}`: adding a fixed initial length `l₀` does not change the Cesàro
limit of the rope lengths `ropeLength l₀ l n / n`. -/
theorem tendsto_ropeLength_div_nat {l₀ : ℝ} {l : ℕ → ℝ} {μ_L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, l i) / (n : ℝ)) atTop (𝓝 μ_L)) :
    Tendsto (fun n : ℕ ↦ ropeLength l₀ l n / (n : ℝ)) atTop (𝓝 μ_L) := by
  have h0 : Tendsto (fun n : ℕ ↦ l₀ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum :
      Tendsto (fun n : ℕ ↦ l₀ / (n : ℝ) + (∑ i ∈ Finset.Icc 1 n, l i) / (n : ℝ)) atTop
        (𝓝 (0 + μ_L)) :=
    h0.add hL
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [ropeLength_def, add_div]

/-- Equation `\eqref{eqn: l2}`: if the Cesàro averages `(∑ i ∈ Icc 1 n, x i) / n` lie within
`ε` of `μ_X` for all `n ≥ N`, then the `k`-th block average over `Icc ((k - 1) * N + 1) (k * N)`
lies within `(2 * k - 1) * ε` of `μ_X`. -/
theorem abs_block_avg_sub_le {x : ℕ → ℝ} {μ_X ε : ℝ} {N k : ℕ}
    (hN_pos : 1 ≤ N) (hk_pos : 1 ≤ k)
    (hN : ∀ n ≥ N, |(∑ i ∈ Finset.Icc 1 n, x i) / (n : ℝ) - μ_X| < ε) :
    |(∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / (N : ℝ) - μ_X| <
      (2 * (k : ℝ) - 1) * ε := by
  have hblock_sum :
      ∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i =
        ∑ i ∈ Finset.Icc 1 (k * N), x i - ∑ i ∈ Finset.Icc 1 ((k - 1) * N), x i := by
    have hmul : k * N = (k - 1) * N + N := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, Nat.add_mul, Nat.one_mul]
    rw [hmul, sum_Icc_split]
    ring
  rw [hblock_sum]
  rcases eq_or_lt_of_le hk_pos with rfl | hk2
  · simp only [Nat.sub_self, zero_mul, one_mul, Nat.cast_one]
    have hempty : ∑ i ∈ Finset.Icc 1 0, x i = 0 := by simp
    rw [hempty, sub_zero]
    have h_eps : |(∑ i ∈ Finset.Icc 1 N, x i) / (N : ℝ) - μ_X| < ε := hN N (le_refl N)
    linarith
  · have hk1_ge : 1 ≤ k - 1 := by omega
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast_k1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk_pos]
    have hid :
        (∑ i ∈ Finset.Icc 1 (k * N), x i - ∑ i ∈ Finset.Icc 1 ((k - 1) * N), x i) / (N : ℝ) - μ_X =
          (k : ℝ) * ((∑ i ∈ Finset.Icc 1 (k * N), x i) / ((k * N : ℕ) : ℝ) - μ_X) -
            ((k - 1 : ℕ) : ℝ) *
              ((∑ i ∈ Finset.Icc 1 ((k - 1) * N), x i) / (((k - 1) * N : ℕ) : ℝ) - μ_X) := by
      push_cast
      field_simp [hN_ne, hk_ne, hk1_ne]
      rw [hcast_k1]
      ring
    rw [hid]
    have htri :
        |(k : ℝ) * ((∑ i ∈ Finset.Icc 1 (k * N), x i) / ((k * N : ℕ) : ℝ) - μ_X) -
            ((k - 1 : ℕ) : ℝ) *
              ((∑ i ∈ Finset.Icc 1 ((k - 1) * N), x i) / (((k - 1) * N : ℕ) : ℝ) - μ_X)| ≤
          |(k : ℝ) * ((∑ i ∈ Finset.Icc 1 (k * N), x i) / ((k * N : ℕ) : ℝ) - μ_X)| +
            |((k - 1 : ℕ) : ℝ) *
              ((∑ i ∈ Finset.Icc 1 ((k - 1) * N), x i) / (((k - 1) * N : ℕ) : ℝ) - μ_X)| :=
      abs_sub _ _
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, hcast_k1] at htri
    have hk_lt := hN (k * N) (Nat.le_mul_of_pos_left N (by omega))
    have hk1_lt := hN ((k - 1) * N) (Nat.le_mul_of_pos_left N hk1_ge)
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos_r : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk1_ge
    have hmul1 := mul_lt_mul_of_pos_left hk_lt hk_pos_r
    have hmul2 := mul_lt_mul_of_pos_left hk1_lt hk1_pos_r
    rw [hcast_k1] at hmul2
    have hadd := add_lt_add hmul1 hmul2
    rw [show (k : ℝ) * ε + ((k : ℝ) - 1) * ε = (2 * (k : ℝ) - 1) * ε by ring] at hadd
    rw [hcast_k1]
    exact htri.trans_lt hadd

private lemma sum_blocks_eq_sum_Icc (f : ℕ → ℝ) (m N : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), f i =
      ∑ i ∈ Finset.Icc 1 (m * N), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, Nat.add_sub_cancel,
      Nat.add_mul, Nat.one_mul, sum_Icc_split]

private lemma block_term_lower_bound {l₀ μ_X μ_L ε : ℝ} {x l : ℕ → ℝ} {m N k : ℕ}
    (hl₀ : 0 < l₀) (hx : ∀ i, 0 < x i) (hl : ∀ i ≥ 1, 0 < l i)
    (hμX : 0 < μ_X)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hε_small : (2 * (m : ℝ) - 1) * ε ≤ μ_X / 2)
    (hN_pos : 1 ≤ N) (hk_lo : 1 ≤ k) (hk_hi : k ≤ m)
    (hx_block : |(∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / (N : ℝ) - μ_X| <
      (2 * (k : ℝ) - 1) * ε)
    (hl_block : |ropeLength l₀ l (k * N) / ((k * N : ℕ) : ℝ) - μ_L| < ε) :
    (μ_X / (2 * (μ_L + 1))) * (1 / (k : ℝ)) ≤
      ∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i / ropeLength l₀ l i := by
  have hR_kN_pos : 0 < ropeLength l₀ l (k * N) :=
    ropeLength_pos hl₀ fun r hr ↦ le_of_lt (hl r (Finset.mem_Icc.mp hr).1)
  have hstep1 :
      (∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / ropeLength l₀ l (k * N) ≤
        ∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i / ropeLength l₀ l i := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ k * N := (Finset.mem_Icc.mp hi).2
    have hRi_pos : 0 < ropeLength l₀ l i :=
      ropeLength_pos hl₀ fun r hr ↦ le_of_lt (hl r (Finset.mem_Icc.mp hr).1)
    have hRi_le : ropeLength l₀ l i ≤ ropeLength l₀ l (k * N) :=
      ropeLength_mono (fun r hr ↦ le_of_lt (hl r hr)) hi_le
    exact div_le_div_of_nonneg_left (le_of_lt (hx i)) hRi_pos hRi_le
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR_ne : ropeLength l₀ l (k * N) ≠ 0 := hR_kN_pos.ne'
  have hstep2 :
      (∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / ropeLength l₀ l (k * N) =
        (1 / (k : ℝ)) *
          (((∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / (N : ℝ)) /
            (ropeLength l₀ l (k * N) / ((k * N : ℕ) : ℝ))) := by
    push_cast
    field_simp [hN_ne, hk_ne, hR_ne]
  have hk_le_m : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk_hi
  have hnum_ge : μ_X / 2 ≤ (∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / (N : ℝ) := by
    have h1 := (abs_lt.mp hx_block).1
    have h2 : (2 * (k : ℝ) - 1) * ε ≤ (2 * (m : ℝ) - 1) * ε := by nlinarith
    linarith
  have hden_pos : 0 < ropeLength l₀ l (k * N) / ((k * N : ℕ) : ℝ) :=
    div_pos hR_kN_pos (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
  have hden_le : ropeLength l₀ l (k * N) / ((k * N : ℕ) : ℝ) ≤ μ_L + 1 := by
    have h1 := (abs_lt.mp hl_block).2
    linarith
  have hratio :
      μ_X / (2 * (μ_L + 1)) ≤
        ((∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / (N : ℝ)) /
          (ropeLength l₀ l (k * N) / ((k * N : ℕ) : ℝ)) := by
    have hdiv1 :
        (μ_X / 2) / (μ_L + 1) ≤
          ((∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / (N : ℝ)) /
            (ropeLength l₀ l (k * N) / ((k * N : ℕ) : ℝ)) :=
      div_le_div₀ (by linarith) hnum_ge hden_pos hden_le
    rw [div_div] at hdiv1
    exact hdiv1
  have hk_inv_nonneg : 0 ≤ 1 / (k : ℝ) := by positivity
  calc
    (μ_X / (2 * (μ_L + 1))) * (1 / (k : ℝ))
      = (1 / (k : ℝ)) * (μ_X / (2 * (μ_L + 1))) := mul_comm _ _
    _ ≤ (1 / (k : ℝ)) *
          (((∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / (N : ℝ)) /
            (ropeLength l₀ l (k * N) / ((k * N : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio hk_inv_nonneg
    _ = (∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i) / ropeLength l₀ l (k * N) :=
        hstep2.symm
    _ ≤ ∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i / ropeLength l₀ l i := hstep1

/-- **Pathwise Block-Averaging Divergence Criterion** (`arXiv:2101.03890v1`, proof of Lemma 2):
if `0 < l₀`, `x i > 0`, `l i > 0`, and the Cesàro averages `(∑ i ∈ Icc 1 n, l i) / n` and
`(∑ i ∈ Icc 1 n, x i) / n` converge to `μ_L ≥ 0` and `μ_X > 0`, respectively, then the
fractional progress partial sums `antSeriesPartialSum l₀ x l m` diverge to `+∞`. -/
theorem antSeriesPartialSum_tendsto_atTop_of_cesaro_tendsto {l₀ μ_X μ_L : ℝ} {x l : ℕ → ℝ}
    (hl₀ : 0 < l₀) (hx : ∀ i, 0 < x i) (hl : ∀ i ≥ 1, 0 < l i)
    (hμX : 0 < μ_X) (hμL : 0 ≤ μ_L)
    (hL : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, l i) / (n : ℝ)) atTop (𝓝 μ_L))
    (hX : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, x i) / (n : ℝ)) atTop (𝓝 μ_X)) :
    Tendsto (antSeriesPartialSum l₀ x l) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  let c : ℝ := μ_X / (2 * (μ_L + 1))
  have hc : 0 < c := by positivity
  obtain ⟨m₀, hm₀⟩ :=
    (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (B / c)).exists
  let m : ℕ := max m₀ 1
  have hm_pos : 1 ≤ m := le_max_right m₀ 1
  have hm_ge_m₀ : m₀ ≤ m := le_max_left m₀ 1
  have hharm_m : B / c ≤ ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) := by
    have hmono :
        ∑ j ∈ Finset.range m₀, (1 / (j + 1 : ℝ)) ≤ ∑ j ∈ Finset.range m, (1 / (j + 1 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_ge_m₀) fun _ _ _ ↦ by positivity
    simp_rw [← Nat.cast_add_one] at hm₀ hmono
    rw [sum_range_succ_eq_sum_Icc (fun k : ℕ ↦ (1 / (k : ℝ))) m] at hmono
    linarith
  let ε : ℝ := min 1 (μ_X / (4 * (m : ℝ)))
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_small : (2 * (m : ℝ) - 1) * ε ≤ μ_X / 2 := by
    have hε_le2 : ε ≤ μ_X / (4 * (m : ℝ)) := min_le_right _ _
    have h1 : (2 * (m : ℝ) - 1) * ε ≤ (2 * (m : ℝ)) * (μ_X / (4 * (m : ℝ))) := by nlinarith
    have h2 : (2 * (m : ℝ)) * (μ_X / (4 * (m : ℝ))) = μ_X / 2 := by
      field_simp [hm_pos_r.ne']
      ring
    linarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_ropeLength_div_nat hL)) ε hε_pos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hX) ε hε_pos
  let N : ℕ := max (max N₁ N₂) 1
  have hN_pos : 1 ≤ N := le_max_right _ 1
  have hN₁_le : N₁ ≤ N := le_trans (le_max_left N₁ N₂) (le_max_left _ 1)
  have hN₂_le : N₂ ≤ N := le_trans (le_max_right N₁ N₂) (le_max_left _ 1)
  have hN_L : ∀ n ≥ N, |ropeLength l₀ l n / (n : ℝ) - μ_L| < ε := fun n hn ↦ by
    simpa [Real.dist_eq] using hN₁ n (le_trans hN₁_le hn)
  have hN_X : ∀ n ≥ N, |(∑ i ∈ Finset.Icc 1 n, x i) / (n : ℝ) - μ_X| < ε := fun n hn ↦ by
    simpa [Real.dist_eq] using hN₂ n (le_trans hN₂_le hn)
  rw [Filter.eventually_atTop]
  refine ⟨m * N + 1, fun M hM ↦ ?_⟩
  have hblock_all :
      B ≤ ∑ k ∈ Finset.Icc 1 m,
        ∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i / ropeLength l₀ l i := by
    calc
      B = c * (B / c) := (mul_div_cancel₀ B hc.ne').symm
      _ ≤ c * ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm_m (le_of_lt hc)
      _ = ∑ k ∈ Finset.Icc 1 m, c * (1 / (k : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m,
            ∑ i ∈ Finset.Icc ((k - 1) * N + 1) (k * N), x i / ropeLength l₀ l i := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Icc.mp hk
          exact block_term_lower_bound hl₀ hx hl hμX hε_pos hε_le1 hε_small hN_pos hk_lo
            hk_hi (abs_block_avg_sub_le hN_pos hk_lo hN_X)
            (hN_L (k * N) (Nat.le_mul_of_pos_left N (by omega)))
  have hsub_sum :
      ∑ i ∈ Finset.Icc 1 (m * N), x i / ropeLength l₀ l i ≤
        antSeriesPartialSum l₀ x l (m * N + 1) := by
    rw [antSeriesPartialSum_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ ?_
    · intro i hi
      obtain ⟨_, hi_hi⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi_hi)
    · refine div_nonneg (le_of_lt (hx i)) (le_of_lt ?_)
      exact ropeLength_pos hl₀ fun r hr ↦ le_of_lt (hl r (Finset.mem_Icc.mp hr).1)
  have hmono_M : antSeriesPartialSum l₀ x l (m * N + 1) ≤ antSeriesPartialSum l₀ x l M :=
    antSeriesPartialSum_mono hl₀ (fun j ↦ le_of_lt (hx j))
      (fun k hk ↦ le_of_lt (hl k hk)) hM
  rw [sum_blocks_eq_sum_Icc] at hblock_all
  exact hblock_all.trans (hsub_sum.trans hmono_M)

private lemma integral_pos_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_pos : ∀ ω, 0 < f ω) (hf_int : Integrable f P) :
    0 < ∫ ω, f ω ∂P := by
  have hnonneg : 0 ≤ ∫ ω, f ω ∂P := integral_nonneg fun ω ↦ le_of_lt (hf_pos ω)
  refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
  have hae : f =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ le_of_lt (hf_pos ω)) hf_int).mp heq.symm
  obtain ⟨ω, hω⟩ := hae.exists
  exact (hf_pos ω).ne' hω

/-- **Lemma 2** (`arXiv:2101.03890v1`, Section 2, integrable `X` form): if
`X_0, X_1, ...` and `L_1, L_2, ...` are positive, independent, identically distributed,
integrable random variables on a probability space `(Ω, P)` and `l₀ > 0`, then almost surely
the partial sums `∑ j < m, X_j / (l₀ + L_1 + ... + L_j)` diverge to `+∞` as `m → ∞`. -/
theorem lemma2_partialSum_tendsto_atTop_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l₀ : ℝ} (hl₀ : 0 < l₀)
    {X : ℕ → Ω → ℝ} (hX_pos : ∀ i ω, 0 < X i ω) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX_int : Integrable (X 0) P)
    {L : ℕ → Ω → ℝ} (hL_pos : ∀ i ≥ 1, ∀ ω, 0 < L i ω)
    (hL_indep : iIndepFun (fun k : ℕ ↦ L (k + 1)) P)
    (hL_ident : ∀ i ≥ 1, IdentDistrib (L i) (L 1) P P) (hL_int : Integrable (L 1) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun m : ℕ ↦ antSeriesPartialSum l₀ (fun j ↦ X j ω) (fun k ↦ L k ω) m)
        atTop atTop := by
  have hX1_int : Integrable (X 1) P := (hX_ident 1).integrable_iff.mpr hX_int
  have hX_slln :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, X (k + 1) ω) / (n : ℝ))
        atTop (𝓝 (∫ ω, X 1 ω ∂P)) :=
    ProbabilityTheory.strong_law_ae_real (fun k ω ↦ X (k + 1) ω) hX1_int
      (fun i j hij ↦ hX_indep.indepFun (Nat.succ_ne_succ_iff.mpr hij))
      (fun k ↦ (hX_ident (k + 1)).trans (hX_ident 1).symm)
  have hL_slln :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, L (k + 1) ω) / (n : ℝ))
        atTop (𝓝 (∫ ω, L 1 ω ∂P)) :=
    ProbabilityTheory.strong_law_ae_real (fun k ω ↦ L (k + 1) ω) hL_int
      (fun i j hij ↦ hL_indep.indepFun hij)
      (fun k ↦ hL_ident (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
  have hμX : 0 < ∫ ω, X 1 ω ∂P := integral_pos_of_pos (hX_pos 1) hX1_int
  have hμL : 0 ≤ ∫ ω, L 1 ω ∂P := le_of_lt (integral_pos_of_pos (hL_pos 1 (le_refl 1)) hL_int)
  filter_upwards [hX_slln, hL_slln] with ω hXω hLω
  have hXω' : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℝ))
      atTop (𝓝 (∫ ω, X 1 ω ∂P)) :=
    hXω.congr fun n ↦ by rw [sum_range_succ_eq_sum_Icc (fun i ↦ X i ω) n]
  have hLω' : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, L i ω) / (n : ℝ))
      atTop (𝓝 (∫ ω, L 1 ω ∂P)) :=
    hLω.congr fun n ↦ by rw [sum_range_succ_eq_sum_Icc (fun i ↦ L i ω) n]
  exact antSeriesPartialSum_tendsto_atTop_of_cesaro_tendsto hl₀ (fun i ↦ hX_pos i ω)
    (fun i hi ↦ hL_pos i hi ω) hμX hμL hLω' hXω'

/-- **Lemma 2** (`arXiv:2101.03890v1`, Section 2, partial-sum divergence form): if
`X_0, X_1, ...` and `L_1, L_2, ...` are positive, independent, identically distributed random
variables on a probability space `(Ω, P)` with `L_1` integrable and `l₀ > 0`, then almost surely
the partial sums `∑ j < m, X_j / (l₀ + L_1 + ... + L_j)` diverge to `+∞` as `m → ∞`. -/
theorem lemma2_partialSum_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l₀ : ℝ} (hl₀ : 0 < l₀)
    {X : ℕ → Ω → ℝ} (hX_pos : ∀ i ω, 0 < X i ω) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {L : ℕ → Ω → ℝ} (hL_pos : ∀ i ≥ 1, ∀ ω, 0 < L i ω)
    (hL_indep : iIndepFun (fun k : ℕ ↦ L (k + 1)) P)
    (hL_ident : ∀ i ≥ 1, IdentDistrib (L i) (L 1) P P) (hL_int : Integrable (L 1) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun m : ℕ ↦ antSeriesPartialSum l₀ (fun j ↦ X j ω) (fun k ↦ L k ω) m)
        atTop atTop := by
  let φ : ℝ → ℝ := fun t ↦ min t 1
  have hφ : Measurable φ := measurable_id.min measurable_const
  let Y : ℕ → Ω → ℝ := fun i ↦ φ ∘ X i
  have hY_pos : ∀ i ω, 0 < Y i ω := fun i ω ↦ lt_min (hX_pos i ω) zero_lt_one
  have hY_indep : iIndepFun Y P := hX_indep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦ (hX_ident i).comp hφ
  have hY_int : Integrable (Y 0) P := by
    refine Integrable.of_bound (hY_ident 0).aemeasurable_fst.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_of_lt (hY_pos 0 ω))]
    exact min_le_right _ _
  filter_upwards [lemma2_partialSum_tendsto_atTop_of_integrable hl₀ hY_pos hY_indep hY_ident
    hY_int hL_pos hL_indep hL_ident hL_int] with ω hω
  refine tendsto_atTop_mono (fun m ↦ ?_) hω
  simp only [antSeriesPartialSum_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact div_le_div_of_nonneg_right (min_le_left _ _)
    (le_of_lt (ropeLength_pos hl₀ fun r hr ↦ le_of_lt (hL_pos r (Finset.mem_Icc.mp hr).1 ω)))

/-- **Lemma 2** (`arXiv:2101.03890v1`, Section 2, `ℝ≥0∞` infinite-series form): under the same
hypotheses, `∑' j : ℕ, ENNReal.ofReal (X j ω / ropeLength l₀ (fun k ↦ L k ω) j) = ⊤`
almost surely. -/
theorem lemma2_ennreal_tsum_eq_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l₀ : ℝ} (hl₀ : 0 < l₀)
    {X : ℕ → Ω → ℝ} (hX_pos : ∀ i ω, 0 < X i ω) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {L : ℕ → Ω → ℝ} (hL_pos : ∀ i ≥ 1, ∀ ω, 0 < L i ω)
    (hL_indep : iIndepFun (fun k : ℕ ↦ L (k + 1)) P)
    (hL_ident : ∀ i ≥ 1, IdentDistrib (L i) (L 1) P P) (hL_int : Integrable (L 1) P) :
    ∀ᵐ ω ∂P,
      (∑' j : ℕ, ENNReal.ofReal (X j ω / ropeLength l₀ (fun k ↦ L k ω) j)) = ⊤ := by
  filter_upwards [lemma2_partialSum_tendsto_atTop hl₀ hX_pos hX_indep hX_ident
    hL_pos hL_indep hL_ident hL_int] with ω hω
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_eq_top.mpr fun b hb ↦ ?_
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp hω (b.toReal + 1)).exists
  refine ⟨m, ?_⟩
  have hnonneg : ∀ j ∈ Finset.range m,
      0 ≤ X j ω / ropeLength l₀ (fun k ↦ L k ω) j := fun j _ ↦
    div_nonneg (le_of_lt (hX_pos j ω)) (le_of_lt (ropeLength_pos hl₀ fun r hr ↦
      le_of_lt (hL_pos r (Finset.mem_Icc.mp hr).1 ω)))
  rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← antSeriesPartialSum_def]
  have hlt : b < ENNReal.ofReal (b.toReal + 1) := by
    calc
      b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
      _ < ENNReal.ofReal (b.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one b.toReal)
  exact hlt.trans_le (ENNReal.ofReal_le_ofReal hm)

/-- **Lemma 2** (`arXiv:2101.03890v1`, Section 2, non-summability form): the series
`j ↦ X j ω / ropeLength l₀ (fun k ↦ L k ω) j` is almost surely not summable in `ℝ`. -/
theorem lemma2_not_summable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l₀ : ℝ} (hl₀ : 0 < l₀)
    {X : ℕ → Ω → ℝ} (hX_pos : ∀ i ω, 0 < X i ω) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {L : ℕ → Ω → ℝ} (hL_pos : ∀ i ≥ 1, ∀ ω, 0 < L i ω)
    (hL_indep : iIndepFun (fun k : ℕ ↦ L (k + 1)) P)
    (hL_ident : ∀ i ≥ 1, IdentDistrib (L i) (L 1) P P) (hL_int : Integrable (L 1) P) :
    ∀ᵐ ω ∂P, ¬ Summable (fun j : ℕ ↦ X j ω / ropeLength l₀ (fun k ↦ L k ω) j) := by
  filter_upwards [lemma2_partialSum_tendsto_atTop hl₀ hX_pos hX_indep hX_ident
    hL_pos hL_indep hL_ident hL_int] with ω hω hsum
  exact not_tendsto_nhds_of_tendsto_atTop hω _ hsum.tendsto_sum_tsum_nat

/-- **Theorem 1** (`arXiv:2101.03890v1`, Sections 1 and 2, finite hitting-time form): in the
stochastic ant on a rubber rope model, the first arrival time
`T(ω) = arrivalTime l₀ (fun j ↦ X j ω) (fun k ↦ L k ω)` satisfies `T(ω) < ∞` almost surely. -/
theorem theorem1_arrivalTime_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l₀ : ℝ} (hl₀ : 0 < l₀)
    {X : ℕ → Ω → ℝ} (hX_pos : ∀ i ω, 0 < X i ω) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {L : ℕ → Ω → ℝ} (hL_pos : ∀ i ≥ 1, ∀ ω, 0 < L i ω)
    (hL_indep : iIndepFun (fun k : ℕ ↦ L (k + 1)) P)
    (hL_ident : ∀ i ≥ 1, IdentDistrib (L i) (L 1) P P) (hL_int : Integrable (L 1) P) :
    ∀ᵐ ω ∂P, arrivalTime l₀ (fun j ↦ X j ω) (fun k ↦ L k ω) < ⊤ := by
  filter_upwards [lemma2_partialSum_tendsto_atTop hl₀ hX_pos hX_indep hX_ident
    hL_pos hL_indep hL_ident hL_int] with ω hω
  rw [arrivalTime_lt_top_iff]
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp hω 1).exists
  refine ⟨m, ?_⟩
  rw [reachesEndpointAt_iff,
    antProgress_eq_of_pos hl₀ (fun k hk ↦ le_of_lt (hL_pos k hk ω))]
  exact hm

/-- **Theorem 1** (`arXiv:2101.03890v1`, Sections 1 and 2, existential arrival form): in the
stochastic ant on a rubber rope model, the ant reaches the right endpoint of the rope in
finite time almost surely. -/
theorem theorem1_reaches_endpoint_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l₀ : ℝ} (hl₀ : 0 < l₀)
    {X : ℕ → Ω → ℝ} (hX_pos : ∀ i ω, 0 < X i ω) (hX_indep : iIndepFun X P)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {L : ℕ → Ω → ℝ} (hL_pos : ∀ i ≥ 1, ∀ ω, 0 < L i ω)
    (hL_indep : iIndepFun (fun k : ℕ ↦ L (k + 1)) P)
    (hL_ident : ∀ i ≥ 1, IdentDistrib (L i) (L 1) P P) (hL_int : Integrable (L 1) P) :
    ∀ᵐ ω ∂P, ∃ m : ℕ, ReachesEndpointAt l₀ (fun j ↦ X j ω) (fun k ↦ L k ω) m := by
  filter_upwards [theorem1_arrivalTime_lt_top hl₀ hX_pos hX_indep hX_ident
    hL_pos hL_indep hL_ident hL_int] with ω hω
  exact (arrivalTime_lt_top_iff _ _ _).mp hω

/-- **Non-vacuity witness**: all joint hypotheses of Lemma 2 and Theorem 1 are simultaneously
satisfied by genuinely non-constant i.i.d. random variables `X` and `L` on the infinite product
probability space `ℕ → Bool × Bool` (with `X i ω ∈ {1, 2}` and `L i ω ∈ {1, 3}`). -/
theorem stochasticModel_hypotheses_nonempty :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (l₀ : ℝ) (X L : ℕ → Ω → ℝ),
      Nontrivial Ω ∧ 0 < l₀ ∧
        (∀ i ω, 0 < X i ω) ∧ iIndepFun X P ∧
        (∀ i, IdentDistrib (X i) (X 0) P P) ∧ Integrable (X 0) P ∧
        (∀ i ≥ 1, ∀ ω, 0 < L i ω) ∧ iIndepFun (fun k : ℕ ↦ L (k + 1)) P ∧
        (∀ i ≥ 1, IdentDistrib (L i) (L 1) P P) ∧ Integrable (L 1) P ∧
        (∃ ω₁ ω₂, X 0 ω₁ ≠ X 0 ω₂) ∧ (∃ ω₁ ω₂, L 1 ω₁ ≠ L 1 ω₂) := by
  let μB : Measure Bool :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)
  have hμB : IsProbabilityMeasure μB := by
    refine ⟨?_⟩
    simp [μB, ENNReal.inv_two_add_inv_two]
  let μ₀ : Measure (Bool × Bool) := μB.prod μB
  let P : Measure (ℕ → Bool × Bool) := Measure.infinitePi (fun _ : ℕ ↦ μ₀)
  let φ₁ : Bool × Bool → ℝ := fun p ↦ if p.1 then 2 else 1
  let φ₂ : Bool × Bool → ℝ := fun p ↦ if p.2 then 3 else 1
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  let X : ℕ → (ℕ → Bool × Bool) → ℝ := fun i ω ↦ φ₁ (ω i)
  let L : ℕ → (ℕ → Bool × Bool) → ℝ := fun i ω ↦ φ₂ (ω i)
  have heval_id : ∀ i j : ℕ, IdentDistrib (Function.eval i : (ℕ → Bool × Bool) → Bool × Bool)
      (Function.eval j) P P := fun i j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) i).hasLaw.identDistrib
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) j).hasLaw
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (heval_id i 0).comp hφ₁
  have hL_ident : ∀ i ≥ 1, IdentDistrib (L i) (L 1) P P := fun i _ ↦ (heval_id i 1).comp hφ₂
  have hX_pos : ∀ i ω, 0 < X i ω := fun i ω ↦ by
    dsimp [X, φ₁]
    split_ifs <;> norm_num
  have hL_pos : ∀ i ≥ 1, ∀ ω, 0 < L i ω := fun i _ ω ↦ by
    dsimp [L, φ₂]
    split_ifs <;> norm_num
  have hX_int : Integrable (X 0) P := by
    refine Integrable.of_bound (hX_ident 0).aemeasurable_fst.aestronglyMeasurable 2 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_of_lt (hX_pos 0 ω))]
    dsimp [X, φ₁]
    split_ifs <;> norm_num
  have hL_int : Integrable (L 1) P := by
    refine Integrable.of_bound (hL_ident 1 le_rfl).aemeasurable_fst.aestronglyMeasurable 3 ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_of_lt (hL_pos 1 le_rfl ω))]
    dsimp [L, φ₂]
    split_ifs <;> norm_num
  have hL_indep_all : iIndepFun L P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ φ₂) (fun _ ↦ hφ₂)
  refine ⟨ℕ → Bool × Bool, inferInstance, P, inferInstance, 1, X, L,
    inferInstance, zero_lt_one, hX_pos,
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ ↦ φ₁) (fun _ ↦ hφ₁),
    hX_ident, hX_int, hL_pos, hL_indep_all.precomp Nat.succ_injective, hL_ident, hL_int,
    ⟨fun _ ↦ (true, false), fun _ ↦ (false, false), by simp [X, φ₁]⟩,
    ⟨fun _ ↦ (false, true), fun _ ↦ (false, false), by simp [L, φ₂]⟩⟩

end

end Papers.arxiv_2101_03890
