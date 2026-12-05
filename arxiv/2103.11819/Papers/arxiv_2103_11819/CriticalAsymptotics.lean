module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11819.Criticality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Fixed-Point Uniqueness, Monotone Convergence, and Marginal Asymptotics

This module formalizes the remaining fixed-point and asymptotic-scaling results from
Sections 2.1 and 2.2 of Nicholas Pomata, *Order, Disorder, and Transitions in Decorated AKLT
States on Bethe Lattices* (`arXiv:2103.11819v1`). All results are proved under standard Lean
axioms.

## Main declarations

- `unique_fixedPoint_iff_gt_on_Ioo`: uniqueness of `W = 1` as a nonnegative fixed point of
  `f_{n,z}` holds iff `W < f_{n,z}(W)` on `(0, 1)` (Section 2.1, item 2).
- `tendsto_iter_zero_ordered_fixedPoint`: monotone convergence of the boundary iterates
  `f_{n,z}^{[M]}(0)` and their central-spin magnetizations to an ordered fixed point `W₀ ∈ (0, 1)`
  whenever `z > 3^{n + 1} + 1` (Section 2.1, item 3).
- `recurMap_linearization`: linearization `f_{n,z}(1 - ε) = 1 - ((z - 1) / 3^{n + 1}) ε + O(ε^2)`
  around the disordered fixed point (Section 2.2).
- `marginalAnsatz`, `marginal_iteration_step`: general power-law iteration ansatz for
  `g(ε) = ε - C ε^r + O(ε^{r + 1})` with `C > 0` and `r ≥ 2` (Section 2.2).
- `marginal_recurMap_iteration_step`, `marginal_magnetization_asymptotics`: specialization of the
  marginal power-law ansatz to `f_{n,z}` and `m_z` at criticality `z = 3^{n + 1} + 1`
  (`eq:mz-power-law`).

## Source correspondence

- `unique_fixedPoint_iff_gt_on_Ioo`: Section 2.1, item 2.
- `tendsto_iter_zero_ordered_fixedPoint`: Section 2.1, item 3.
- `recurMap_linearization`: Section 2.2, first display of `eq:mzdecay`.
- `marginalAnsatz`, `marginal_iteration_step`: Section 2.2, marginal iteration ansatz.
- `marginal_recurMap_iteration_step`, `marginal_magnetization_asymptotics`: Section 2.2,
  `eq:mz-power-law`.

## Formalization Notes

In Section 2.2, the printed hypothesis for the general marginal iteration ansatz writes
`g(ε) = 1 - C ε^r + O(ε^{r + 1})` instead of `g(ε) = ε - C ε^r + O(ε^{r + 1})`, whereas the
application immediately below sets `g(1 - W) = 1 - f_{n,z}(W) = ε - C ε^3 + O(ε^4)`. The
statement `marginal_iteration_step` uses the intended leading term `ε`.
-/

public section

namespace Papers.arxiv_2103_11819

open Asymptotics Filter Finset Topology

private lemma continuous_recurNum (n z : ℕ) : Continuous (recurNum n z) := by
  have h : recurNum n z = fun W ↦
      ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * W ^ i := by
    ext W
    exact recurNum_def n z W
  rw [h]
  fun_prop

private lemma continuous_recurDen (n z : ℕ) : Continuous (recurDen n z) := by
  have h : recurDen n z = fun W ↦
      ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * W ^ i := by
    ext W
    exact recurDen_def n z W
  rw [h]
  fun_prop

private lemma continuousOn_recurMap (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    ContinuousOn (recurMap n z) (Set.Ici 0) := by
  have h : recurMap n z = fun W ↦ recurNum n z W / recurDen n z W := by
    ext W
    exact recurMap_def n z W
  rw [h]
  exact ContinuousOn.div (continuous_recurNum n z).continuousOn
    (continuous_recurDen n z).continuousOn (fun _ hW ↦ ne_of_gt (recurDen_pos n hz hW))

private lemma continuousOn_magnetization (z : ℕ) :
    ContinuousOn (magnetization z) (Set.Ici 0) := by
  have h : magnetization z = fun W ↦
      (∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * W ^ i) /
        ∑ i ∈ range (z + 1), W ^ i := by
    ext W
    exact magnetization_def z W
  rw [h]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun W hW ↦ ?_
  exact ne_of_gt <| sum_pos' (fun i _ ↦ pow_nonneg hW i)
    ⟨0, mem_range.mpr (Nat.succ_pos z), by simp⟩

private lemma three_le_three_pow_succ (n : ℕ) : 3 ≤ 3 ^ (n + 1) := by
  calc
    3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n)

/-- Uniqueness of `W = 1` as a nonnegative fixed point of `f_{n,z}` is equivalent to
`W < f_{n,z}(W)` on the open interval `(0, 1)`. -/
theorem unique_fixedPoint_iff_gt_on_Ioo (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (∀ W : ℝ, 0 ≤ W → recurMap n z W = W → W = 1) ↔
      ∀ W ∈ Set.Ioo (0 : ℝ) 1, W < recurMap n z W := by
  constructor
  · intro huniq W hW
    by_contra hle
    push Not at hle
    set g : ℝ → ℝ := fun x ↦ x - recurMap n z x
    have hg_cont : ContinuousOn g (Set.Icc 0 W) :=
      continuousOn_id.sub ((continuousOn_recurMap n hz).mono fun x hx ↦ hx.1)
    have hg0 : g 0 ≤ 0 := by
      dsimp [g]
      linarith [recurMap_pos n hz le_rfl]
    have hgW : 0 ≤ g W := by
      dsimp [g]
      linarith
    obtain ⟨W₀, hW₀_mem, hW₀_eq⟩ := intermediate_value_Icc (le_of_lt hW.1) hg_cont ⟨hg0, hgW⟩
    have hfix : recurMap n z W₀ = W₀ := (sub_eq_zero.mp (by simpa [g] using hW₀_eq)).symm
    have hW₀_one : W₀ = 1 := huniq W₀ hW₀_mem.1 hfix
    linarith [hW₀_mem.2, hW.2]
  · intro hgt W hW hfix
    rcases lt_trichotomy W 1 with hlt | rfl | hgt1
    · rcases eq_or_lt_of_le hW with rfl | hWpos
      · linarith [recurMap_pos n hz le_rfl]
      · exact absurd hfix (ne_of_gt (hgt W ⟨hWpos, hlt⟩))
    · rfl
    · have hWpos : 0 < W := lt_trans zero_lt_one hgt1
      have hWinv_mem : W⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨inv_pos.mpr hWpos, inv_lt_one_of_one_lt₀ hgt1⟩
      have hWinv_lt : W⁻¹ < recurMap n z W⁻¹ := hgt W⁻¹ hWinv_mem
      rw [recurMap_inv n hz (ne_of_gt hWpos), hfix] at hWinv_lt
      exact absurd hWinv_lt (lt_irrefl _)

/-- When `z > 3^{n + 1} + 1`, the iterates `f_{n,z}^{[M]}(0)` increase strictly and converge to an
ordered fixed point `W₀ ∈ (0, 1)` with strictly positive central-spin magnetization. -/
theorem tendsto_iter_zero_ordered_fixedPoint (n z : ℕ) (hz : 3 ^ (n + 1) + 1 < z) :
    ∃ W₀ ∈ Set.Ioo (0 : ℝ) 1,
      recurMap n z W₀ = W₀ ∧ 0 < magnetization z W₀ ∧
      Tendsto (fun M ↦ (recurMap n z)^[M] 0) atTop (nhds W₀) ∧
      Tendsto (fun M ↦ magnetization z ((recurMap n z)^[M] 0))
        atTop (nhds (magnetization z W₀)) := by
  have h3pow : 3 ≤ 3 ^ (n + 1) := three_le_three_pow_succ n
  have hz1 : 1 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  obtain ⟨Wstar, ⟨hWs0, hWs1⟩, hWs_fix, _⟩ := exists_ordered_fixedPoint n z hz
  set u : ℕ → ℝ := fun M ↦ (recurMap n z)^[M] 0
  have hu_bounds : ∀ M : ℕ, 0 ≤ u M ∧ u M < Wstar := by
    intro M
    induction M with
    | zero => exact ⟨le_rfl, hWs0⟩
    | succ M ih =>
      have hstep : u (M + 1) = recurMap n z (u M) := Function.iterate_succ_apply' _ M 0
      rw [hstep]
      refine ⟨le_of_lt (recurMap_pos n hz1 ih.1), ?_⟩
      rw [← hWs_fix]
      exact recurMap_strictMonoOn n hz2 ih.1 (le_of_lt hWs0) ih.2
  have hu_step : ∀ M : ℕ, u M < u (M + 1) := by
    intro M
    induction M with
    | zero =>
      change 0 < recurMap n z 0
      exact recurMap_pos n hz1 le_rfl
    | succ M ih =>
      have h1 : u (M + 1) = recurMap n z (u M) := Function.iterate_succ_apply' _ M 0
      have h2 : u (M + 2) = recurMap n z (u (M + 1)) := Function.iterate_succ_apply' _ (M + 1) 0
      rw [h1, h2]
      exact recurMap_strictMonoOn n hz2 (hu_bounds M).1 (hu_bounds (M + 1)).1 ih
  have hu_mono : Monotone u := (strictMono_nat_of_lt_succ hu_step).monotone
  have hu_bdd : BddAbove (Set.range u) := by
    refine ⟨Wstar, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact le_of_lt (hu_bounds M).2
  set W₀ : ℝ := ⨆ M, u M
  have hu_tendsto : Tendsto u atTop (nhds W₀) := tendsto_atTop_ciSup hu_mono hu_bdd
  have hW₀_pos : 0 < W₀ := by
    have hu1 : 0 < u 1 := by
      change 0 < recurMap n z 0
      exact recurMap_pos n hz1 le_rfl
    exact lt_of_lt_of_le hu1 (le_ciSup hu_bdd 1)
  have hW₀_le : W₀ ≤ Wstar := ciSup_le fun M ↦ le_of_lt (hu_bounds M).2
  have hW₀_lt1 : W₀ < 1 := lt_of_le_of_lt hW₀_le hWs1
  have hW₀_mem : W₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hW₀_pos, hW₀_lt1⟩
  have hf_cont : ContinuousAt (recurMap n z) W₀ :=
    (continuousOn_recurMap n hz1).continuousAt (Ici_mem_nhds hW₀_pos)
  have hf_lim : Tendsto (fun M ↦ recurMap n z (u M)) atTop (nhds (recurMap n z W₀)) :=
    hf_cont.tendsto.comp hu_tendsto
  have hshift_lim : Tendsto (fun M ↦ recurMap n z (u M)) atTop (nhds W₀) := by
    have heq : (fun M ↦ recurMap n z (u M)) = fun M ↦ u (M + 1) := by
      ext M
      exact (Function.iterate_succ_apply' (recurMap n z) M 0).symm
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).mpr hu_tendsto
  have hfix : recurMap n z W₀ = W₀ := tendsto_nhds_unique hf_lim hshift_lim
  have hm_pos : 0 < magnetization z W₀ :=
    magnetization_pos_of_lt_one hz1 (le_of_lt hW₀_pos) hW₀_lt1
  have hm_cont : ContinuousAt (magnetization z) W₀ :=
    (continuousOn_magnetization z).continuousAt (Ici_mem_nhds hW₀_pos)
  have hm_lim : Tendsto (fun M ↦ magnetization z (u M)) atTop (nhds (magnetization z W₀)) :=
    hm_cont.tendsto.comp hu_tendsto
  exact ⟨W₀, hW₀_mem, hfix, hm_pos, hu_tendsto, hm_lim⟩

private lemma recurDen_one_eq (n z : ℕ) :
    recurDen n z 1 = (3 : ℝ) ^ n * (z : ℝ) * ((z : ℝ) + 1) := by
  have hsum_id : 2 * ∑ i ∈ range z, (i : ℝ) = (z : ℝ) * ((z : ℝ) - 1) := by
    induction z with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  rw [recurDen_def]
  simp only [one_pow, mul_one]
  have hrewrite :
      ∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) =
        (z : ℝ) * ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 1 + (z : ℝ)) - 2 * ∑ i ∈ range z, (i : ℝ) := by
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    ring
  rw [hrewrite, hsum_id]
  ring

private lemma recurDen_one_sub_isBigO (n z : ℕ) :
    (fun ε ↦ recurDen n z (1 - ε) - recurDen n z 1) =O[nhds 0] (fun ε ↦ ε) := by
  have hterm : ∀ i : ℕ,
      HasDerivAt (fun ε : ℝ ↦
          ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (1 - ε) ^ i)
        (((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
          ((i : ℝ) * (1 - (0 : ℝ)) ^ (i - 1) * (-1))) 0 := by
    intro i
    have hpow := (hasDerivAt_pow i (1 - (0 : ℝ))).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    simpa [mul_assoc] using hpow.const_mul
      ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ))
  have hsum := HasDerivAt.sum fun i (_ : i ∈ range z) ↦ hterm i
  have hd : HasDerivAt (fun ε ↦ recurDen n z (1 - ε))
      (∑ i ∈ range z, ((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) *
        ((i : ℝ) * (1 - (0 : ℝ)) ^ (i - 1) * (-1))) 0 := by
    convert hsum using 1
    ext ε
    simp [recurDen_def]
  simpa using hd.isBigO_sub

/-- Linearization of the ratio recurrence map near the disordered fixed point `W = 1`:
`f_{n,z}(1 - ε) = 1 - ((z - 1) / 3^{n + 1}) ε + O(ε^2)`. -/
theorem recurMap_linearization (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (fun ε ↦ recurMap n z (1 - ε) - (1 - ((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1) * ε))
      =O[nhds 0] (fun ε ↦ ε ^ 2) := by
  set c : ℝ := ((z : ℝ) - 1) / (3 : ℝ) ^ (n + 1)
  set D₀ : ℝ := (3 : ℝ) ^ n * (z : ℝ) * ((z : ℝ) + 1)
  set c₁ : ℝ := (z : ℝ) * ((z : ℝ) + 1) / 3 * ((3 : ℝ) ^ (n + 1) - (z : ℝ) + 1)
  set c₂ : ℝ := (z : ℝ) * ((z : ℝ) ^ 2 - 1) / 6 * ((3 : ℝ) ^ (n + 1) - (z : ℝ) + 1)
  set c₃ : ℝ := (z : ℝ) * ((z : ℝ) ^ 2 - 1) * ((z : ℝ) - 2) / 60 *
    (10 * (3 : ℝ) ^ n - 3 * (z : ℝ) + 4)
  have hD₀_pos : 0 < D₀ := by
    dsimp [D₀]
    have h3 : (0 : ℝ) < (3 : ℝ) ^ n := pow_pos (by norm_num) n
    have hz0 : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
    have hz2 : (0 : ℝ) < (z : ℝ) + 1 := by linarith
    positivity
  have hc₁_eq : (1 - c) * D₀ = c₁ := by
    dsimp [c, D₀, c₁]
    have h3ne : (3 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_succ] at h3ne ⊢
    field_simp [h3ne]
    ring
  have hpow4 : (fun ε : ℝ ↦ ε ^ 4) =O[nhds 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have hsq : (fun ε : ℝ ↦ ε ^ 2) =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (continuous_pow 2).continuousAt.isBigO_one ℝ
    refine ((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (nhds 0)).mul hsq).congr'
      (Eventually.of_forall fun ε ↦ by ring) (Eventually.of_forall fun ε ↦ by ring)
  have hpow3 : (fun ε : ℝ ↦ ε ^ 3) =O[nhds 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have h1 : (fun ε : ℝ ↦ ε) =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      continuous_id.continuousAt.isBigO_one ℝ
    refine ((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (nhds 0)).mul h1).congr'
      (Eventually.of_forall fun ε ↦ by ring) (Eventually.of_forall fun ε ↦ by ring)
  have hnum4 : (fun ε ↦ recurDiffNum n z ε - (c₁ * ε - c₂ * ε ^ 2 + c₃ * ε ^ 3))
      =O[nhds 0] (fun ε ↦ ε ^ 2) :=
    (recurMap_numerator_expansion n z).trans hpow4
  have hnum2 : (fun ε ↦ recurDiffNum n z ε - c₁ * ε) =O[nhds 0] (fun ε ↦ ε ^ 2) := by
    have hquad : (fun ε : ℝ ↦ -c₂ * ε ^ 2 + c₃ * ε ^ 3) =O[nhds 0] (fun ε : ℝ ↦ ε ^ 2) :=
      ((isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (nhds 0)).const_mul_left (-c₂)).add
        (hpow3.const_mul_left c₃)
    refine (hnum4.add hquad).congr' (Eventually.of_forall fun ε ↦ by ring) EventuallyEq.rfl
  have hden_diff : (fun ε ↦ D₀ - recurDen n z (1 - ε)) =O[nhds 0] (fun ε ↦ ε) := by
    have h := (recurDen_one_sub_isBigO n z).neg_left
    refine h.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    rw [recurDen_one_eq]
    ring
  have hden_term : (fun ε ↦ (1 - c) * ε * (D₀ - recurDen n z (1 - ε)))
      =O[nhds 0] (fun ε ↦ ε ^ 2) := by
    have hlin : (fun ε : ℝ ↦ (1 - c) * ε) =O[nhds 0] (fun ε : ℝ ↦ ε) :=
      (isBigO_refl _ _).const_mul_left (1 - c)
    refine (hlin.mul hden_diff).congr' EventuallyEq.rfl (Eventually.of_forall fun ε ↦ by ring)
  have hcomb : (fun ε ↦ recurDiffNum n z ε - (1 - c) * ε * recurDen n z (1 - ε))
      =O[nhds 0] (fun ε ↦ ε ^ 2) := by
    refine (hnum2.add hden_term).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    rw [← hc₁_eq]
    ring
  have hden_cont : Continuous (fun ε ↦ recurDen n z (1 - ε)) :=
    (continuous_recurDen n z).comp (continuous_const.sub continuous_id)
  have hden_lim : Tendsto (fun ε ↦ recurDen n z (1 - ε)) (nhds 0) (nhds D₀) := by
    have h0 : recurDen n z (1 - (0 : ℝ)) = D₀ := by
      simp [recurDen_one_eq, D₀]
    rw [← h0]
    exact hden_cont.continuousAt
  have hden_ev : ∀ᶠ ε in nhds 0, D₀ / 2 ≤ recurDen n z (1 - ε) :=
    hden_lim.eventually (le_mem_nhds (half_lt_self hD₀_pos))
  obtain ⟨K, hK⟩ := hcomb.bound
  refine IsBigO.of_bound (K / (D₀ / 2)) ?_
  filter_upwards [hK, hden_ev] with ε hKε hden_ge
  have hden_pos : 0 < recurDen n z (1 - ε) := lt_of_lt_of_le (half_pos hD₀_pos) hden_ge
  have hden_ne : recurDen n z (1 - ε) ≠ 0 := ne_of_gt hden_pos
  have hid : recurMap n z (1 - ε) - (1 - c * ε) =
      (recurDiffNum n z ε - (1 - c) * ε * recurDen n z (1 - ε)) / recurDen n z (1 - ε) := by
    rw [recurMap_def, recurDiffNum_def]
    field_simp [hden_ne]
    ring
  rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
  calc
    |recurDiffNum n z ε - (1 - c) * ε * recurDen n z (1 - ε)| / recurDen n z (1 - ε)
      ≤ (K * ‖ε ^ 2‖) / (D₀ / 2) :=
        div_le_div₀ (le_trans (abs_nonneg _) hKε) hKε (half_pos hD₀_pos) hden_ge
    _ = K / (D₀ / 2) * ‖ε ^ 2‖ := by ring

/-- Leading power-law ansatz `((r - 1) C M)^{-1 / (r - 1)}` for marginal fixed-point iteration. -/
noncomputable def marginalAnsatz (r : ℕ) (C : ℝ) (M : ℕ) : ℝ :=
  (((r - 1 : ℕ) : ℝ) * C * (M : ℝ)) ^ (-(1 : ℝ) / ((r - 1 : ℕ) : ℝ))

lemma marginalAnsatz_def (r : ℕ) (C : ℝ) (M : ℕ) :
    marginalAnsatz r C M =
      (((r - 1 : ℕ) : ℝ) * C * (M : ℝ)) ^ (-(1 : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
  unfold marginalAnsatz
  rfl

private lemma one_add_rpow_neg_sub_linear_bound {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 + t) ^ (-α) - (1 - α * t)‖ ≤ α * (α + 1) * t ^ 2 := by
  have hk_bound : ∀ s : ℝ, 0 ≤ s → ‖(1 + s) ^ (-α - 1) - 1‖ ≤ (α + 1) * s := by
    intro s hs
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) s,
        HasDerivWithinAt (fun x : ℝ ↦ (1 + x) ^ (-α - 1))
          ((-α - 1) * (1 + u) ^ (-α - 2)) (Set.Icc 0 s) u := by
      intro u hu
      have h1u : 0 < 1 + u := by linarith [hu.1]
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (-α - 1))
          ((-α - 1) * (1 + u) ^ (-α - 1 - 1)) (1 + u) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt h1u))
      have hcomp := hd2.comp u hd1
      have hexp : -α - 1 - 1 = -α - 2 := by ring
      rw [mul_one, hexp] at hcomp
      exact hcomp.hasDerivWithinAt
    have hnorm : ∀ u ∈ Set.Icc (0 : ℝ) s, ‖(-α - 1) * (1 + u) ^ (-α - 2)‖ ≤ α + 1 := by
      intro u hu
      have h1u_ge : (1 : ℝ) ≤ 1 + u := by linarith [hu.1]
      have hpow_le : (1 + u) ^ (-α - 2) ≤ 1 := by
        calc
          (1 + u) ^ (-α - 2) ≤ (1 + u) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1u_ge (by linarith)
          _ = 1 := Real.rpow_zero _
      have hpow_nonneg : 0 ≤ (1 + u) ^ (-α - 2) := Real.rpow_nonneg (by linarith [hu.1]) _
      rw [Real.norm_eq_abs, abs_mul, show |-α - 1| = α + 1 by
        rw [show -α - 1 = -(α + 1) by ring, abs_neg, abs_of_pos (by linarith)],
        abs_of_nonneg hpow_nonneg]
      nlinarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hnorm
      (convex_Icc 0 s) (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs)
    simpa [Real.norm_eq_abs, abs_of_nonneg hs] using hmvt
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (fun x : ℝ ↦ (1 + x) ^ (-α) - (1 - α * x))
        ((-α) * (1 + s) ^ (-α - 1) + α) (Set.Icc 0 t) s := by
    intro s hs
    have h1s : 0 < 1 + s := by linarith [hs.1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := (hasDerivAt_id s).const_add 1
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ (-α)) ((-α) * (1 + s) ^ (-α - 1)) (1 + s) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt h1s))
    have hcomp : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-α)) ((-α) * (1 + s) ^ (-α - 1)) s := by
      have hc := hd2.comp s hd1
      rw [mul_one] at hc
      exact hc
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - α * x) (-α) s := by
      simpa using ((hasDerivAt_id s).const_mul α).const_sub 1
    have hsub := (hcomp.sub hlin).hasDerivWithinAt (s := Set.Icc 0 t)
    rwa [sub_neg_eq_add] at hsub
  have hh_norm : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖(-α) * (1 + s) ^ (-α - 1) + α‖ ≤ α * (α + 1) * t := by
    intro s hs
    have hfac : (-α) * (1 + s) ^ (-α - 1) + α = (-α) * ((1 + s) ^ (-α - 1) - 1) := by ring
    rw [hfac, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hα]
    calc
      α * ‖(1 + s) ^ (-α - 1) - 1‖ ≤ α * ((α + 1) * s) :=
        mul_le_mul_of_nonneg_left (hk_bound s hs.1) (le_of_lt hα)
      _ ≤ α * ((α + 1) * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.2 (by linarith)) (le_of_lt hα)
      _ = α * (α + 1) * t := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hh_deriv hh_norm
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hval : (1 + (0 : ℝ)) ^ (-α) - (1 - α * 0) = 0 := by simp
  rw [hval, sub_zero, sub_zero, Real.norm_eq_abs t, abs_of_nonneg ht] at hmvt
  simpa [pow_two, mul_assoc] using hmvt

/-- General marginal power-law iteration step: if `g(ε) = ε - C ε^r + O(ε^{r + 1})` as `ε → 0⁺`
with `C > 0` and `r ≥ 2`, then `g(x_M) - x_{M + 1} = O(M^{-r / (r - 1)})` for
`x_M = ((r - 1) C M)^{-1 / (r - 1)}`. -/
theorem marginal_iteration_step {g : ℝ → ℝ} {C : ℝ} (hC : 0 < C) {r : ℕ} (hr : 2 ≤ r)
    (hg : (fun ε ↦ g ε - (ε - C * ε ^ r)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (r + 1))) :
    (fun M : ℕ ↦ g (marginalAnsatz r C M) - marginalAnsatz r C (M + 1))
      =O[atTop] (fun M : ℕ ↦ (M : ℝ) ^ (-((r : ℝ) / ((r - 1 : ℕ) : ℝ)))) := by
  set p : ℝ := ((r - 1 : ℕ) : ℝ)
  have hp_ge1 : 1 ≤ p := by
    dsimp [p]
    exact Nat.one_le_cast.mpr (by omega)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp_ge1
  have hr_eq : (r : ℝ) = p + 1 := by
    dsimp [p]
    have h1 : 1 ≤ r := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
    ring
  set α : ℝ := 1 / p
  have hα_pos : 0 < α := div_pos zero_lt_one hp_pos
  have hneg_α : -(1 : ℝ) / p = -α := by
    dsimp [α]
    ring
  have hpC_pos : 0 < p * C := mul_pos hp_pos hC
  set x : ℕ → ℝ := marginalAnsatz r C
  have hx_eq : ∀ {M : ℕ}, 1 ≤ M → x M = (p * C) ^ (-α) * (M : ℝ) ^ (-α) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp [x]
    rw [marginalAnsatz_def, hneg_α, Real.mul_rpow (le_of_lt hpC_pos) (le_of_lt hMpos)]
  have hx_pos : ∀ {M : ℕ}, 1 ≤ M → 0 < x M := by
    intro M hM
    rw [hx_eq hM]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    exact mul_pos (Real.rpow_pos_of_pos hpC_pos _) (Real.rpow_pos_of_pos hMpos _)
  have hx_tendsto0 : Tendsto x atTop (nhds 0) := by
    have hM_rpow : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-α)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun M : ℕ ↦ (p * C) ^ (-α) * (M : ℝ) ^ (-α)) atTop (nhds 0) := by
      simpa using hM_rpow.const_mul ((p * C) ^ (-α))
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact (hx_eq hM).symm
  have hx_tendsto : Tendsto x atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_tendsto0
      (by filter_upwards [eventually_ge_atTop 1] with M hM; exact hx_pos hM)
  have hpart1_raw := hg.comp_tendsto hx_tendsto
  have hpow_r1 : (fun M : ℕ ↦ (x M) ^ (r +
    1)) =O[atTop] (fun M : ℕ ↦ (M : ℝ) ^ (-((r : ℝ) / p))) := by
    refine IsBigO.of_bound (((p * C) ^ (-α)) ^ (r + 1)) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM_ge1
    rw [hx_eq hM, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (-α)) (r + 1),
      ← Real.rpow_mul (le_of_lt hM_pos)]
    have hexp_le : -α * ((r + 1 : ℕ) : ℝ) ≤ -((r : ℝ) / p) := by
      dsimp [α]
      rw [Nat.cast_add, Nat.cast_one]
      have hle : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hp_pos)
      linarith [show -(1 / p) * ((r : ℝ) + 1) = -(((r : ℝ) + 1) / p) by ring]
    have hle_rpow : (M : ℝ) ^ (-α * ((r + 1 : ℕ) : ℝ)) ≤ (M : ℝ) ^ (-((r : ℝ) / p)) :=
      Real.rpow_le_rpow_of_exponent_le hM_ge1 hexp_le
    have hpos1 : 0 < ((p * C) ^ (-α)) ^ (r + 1) := pow_pos (Real.rpow_pos_of_pos hpC_pos _) _
    have hpos2 : 0 < (M : ℝ) ^ (-α * ((r + 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hM_pos _
    have hpos3 : 0 < (M : ℝ) ^ (-((r : ℝ) / p)) := Real.rpow_pos_of_pos hM_pos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hpos1 hpos2), abs_of_pos hpos3]
    exact mul_le_mul_of_nonneg_left hle_rpow (le_of_lt hpos1)
  have hpart1 : (fun M : ℕ ↦ g (x M) - (x M - C * (x M) ^ r))
      =O[atTop] (fun M : ℕ ↦ (M : ℝ) ^ (-((r : ℝ) / p))) :=
    hpart1_raw.trans hpow_r1
  have hpart2 : (fun M : ℕ ↦ (x M - C * (x M) ^ r) - x (M + 1))
      =O[atTop] (fun M : ℕ ↦ (M : ℝ) ^ (-((r : ℝ) / p))) := by
    refine IsBigO.of_bound ((p * C) ^ (-α) * (α * (α + 1))) ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM_ge1
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hxM_pos : 0 < x M := hx_pos hM
    have hx_pow_r_sub1 : (x M) ^ (r - 1) = (p * C * (M : ℝ))⁻¹ := by
      dsimp [x]
      rw [marginalAnsatz_def, hneg_α, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt (mul_pos hpC_pos hM_pos))]
      have hexp : -α * p = -1 := by
        dsimp [α]
        field_simp [ne_of_gt hp_pos]
      change (p * C * (M : ℝ)) ^ (-α * p) = (p * C * (M : ℝ))⁻¹
      rw [hexp, Real.rpow_neg_one]
    have hx_pow_r : C * (x M) ^ r = x M * (α * (M : ℝ)⁻¹) := by
      have hr_split : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr_split, pow_succ, hx_pow_r_sub1]
      dsimp [α]
      field_simp [ne_of_gt hp_pos, ne_of_gt hC, hM_ne]
    have hx_succ : x (M + 1) = x M * (1 + (M : ℝ)⁻¹) ^ (-α) := by
      dsimp [x]
      rw [marginalAnsatz_def, marginalAnsatz_def, hneg_α]
      have harg : p * C * ((M + 1 : ℕ) : ℝ) = (p * C * (M : ℝ)) * (1 + (M : ℝ)⁻¹) := by
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hM_ne]
      rw [harg, Real.mul_rpow (le_of_lt (mul_pos hpC_pos hM_pos)) (by positivity)]
    have hdiff_eq : (x M - C * (x M) ^ r) - x (M + 1) =
        -(x M * ((1 + (M : ℝ)⁻¹) ^ (-α) - (1 - α * (M : ℝ)⁻¹))) := by
      rw [hx_pow_r, hx_succ]
      ring
    rw [hdiff_eq, norm_neg, norm_mul, Real.norm_eq_abs, abs_of_pos hxM_pos]
    have hmvt := one_add_rpow_neg_sub_linear_bound hα_pos (inv_nonneg.mpr (le_of_lt hM_pos))
    have hpow_le : (M : ℝ) ^ (-α) * ((M : ℝ)⁻¹) ^ 2 ≤ (M : ℝ) ^ (-((r : ℝ) / p)) := by
      have hinv2 : ((M : ℝ)⁻¹) ^ 2 = (M : ℝ) ^ (-2 : ℝ) := by
        rw [inv_pow, ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_neg (le_of_lt hM_pos)]
        norm_num
      rw [hinv2, ← Real.rpow_add hM_pos]
      refine Real.rpow_le_rpow_of_exponent_le hM_ge1 ?_
      rw [hr_eq]
      have hdiv : (p + 1) / p = 1 + α := by
        dsimp [α]
        field_simp [ne_of_gt hp_pos]
      linarith
    have hpos_rpow : 0 < (M : ℝ) ^ (-((r : ℝ) / p)) := Real.rpow_pos_of_pos hM_pos _
    rw [Real.norm_eq_abs ((M : ℝ) ^ (-((r : ℝ) / p))), abs_of_pos hpos_rpow]
    calc
      x M * ‖(1 + (M : ℝ)⁻¹) ^ (-α) - (1 - α * (M : ℝ)⁻¹)‖
        ≤ x M * (α * (α + 1) * ((M : ℝ)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hmvt (le_of_lt hxM_pos)
      _ = (p * C) ^ (-α) * (α * (α + 1)) * ((M : ℝ) ^ (-α) * ((M : ℝ)⁻¹) ^ 2) := by
          rw [hx_eq hM]
          ring
      _ ≤ (p * C) ^ (-α) * (α * (α + 1)) * (M : ℝ) ^ (-((r : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hpow_le
            (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hpC_pos _)) (by positivity))
  refine (hpart1.add hpart2).congr' (Eventually.of_forall fun M ↦ ?_) EventuallyEq.rfl
  dsimp [x]
  ring

/-- Critical power-law iteration step for `1 - f_{n,z}(1 - x_M)` at `z = 3^{n + 1} + 1` with
`x_M = sqrt(30 / ((z^2 - 4) M))`. -/
theorem marginal_recurMap_iteration_step (n z : ℕ) (hz : z = 3 ^ (n + 1) + 1) :
    let x : ℕ → ℝ := fun M ↦ Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))
    (fun M : ℕ ↦ (1 - recurMap n z (1 - x M)) - x (M + 1))
      =O[atTop] (fun M : ℕ ↦ (M : ℝ) ^ (-(3 : ℝ) / 2)) := by
  dsimp only
  have h3pow : 3 ≤ 3 ^ (n + 1) := three_le_three_pow_succ n
  have hz3 : 3 ≤ z := by omega
  set C : ℝ := ((z : ℝ) ^ 2 - 4) / 60
  have hC : 0 < C := by
    have hz3r : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz3
    dsimp [C]
    nlinarith
  have hg : (fun ε ↦ (1 - recurMap n z (1 - ε)) - (ε - C * ε ^ 3))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ (3 + 1)) := by
    have h0 := (marginal_recurMap_asymptotics n z hz).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine h0.neg_left.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
    dsimp [C]
    ring
  have hstep := marginal_iteration_step hC (by omega : 2 ≤ 3) hg
  have hansatz_eq : ∀ {M : ℕ}, 1 ≤ M →
      marginalAnsatz 3 C M = Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [marginalAnsatz_def]
    have hbase : 0 ≤ 2 * C * (M : ℝ) := by positivity
    have hrpow : (2 * C * (M : ℝ)) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (2 * C * (M : ℝ)) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hbase,
        ← Real.sqrt_eq_rpow, one_div]
    have hcast : ((3 - 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast, hrpow]
    exact (marginal_asymptotic_coeffs hz3 hM).1
  refine hstep.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    rw [hansatz_eq hM, hansatz_eq (Nat.le_succ_of_le hM)]
  · refine Eventually.of_forall fun M ↦ ?_
    dsimp only
    congr 1
    norm_num

/-- Critical power-law magnetization asymptotics at `z = 3^{n + 1} + 1`:
`m_z(1 - x_M) = (z / 2) sqrt((z + 2) / (z - 2) * 5 / (6 M)) + O(M⁻¹)`. -/
theorem marginal_magnetization_asymptotics (n z : ℕ) (hz : z = 3 ^ (n + 1) + 1) :
    let x : ℕ → ℝ := fun M ↦ Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))
    (fun M : ℕ ↦
      magnetization z (1 - x M) -
        ((z : ℝ) / 2) * Real.sqrt (((z : ℝ) + 2) / ((z : ℝ) - 2) * (5 / (6 * (M : ℝ)))))
      =O[atTop] (fun M : ℕ ↦ (M : ℝ)⁻¹) := by
  dsimp only
  have h3pow : 3 ≤ 3 ^ (n + 1) := three_le_three_pow_succ n
  have hz3 : 3 ≤ z := by omega
  have hz2_sub4 : 0 < (z : ℝ) ^ 2 - 4 := by
    have hz3r : (3 : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hz3
    nlinarith
  set x : ℕ → ℝ := fun M ↦ Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ)))
  have hx_tendsto : Tendsto x atTop (nhds 0) := by
    have hinv : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinner : Tendsto (fun M : ℕ ↦ 30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))) atTop (nhds 0) := by
      have hmul : Tendsto (fun M : ℕ ↦ (30 / ((z : ℝ) ^ 2 - 4)) * (M : ℝ)⁻¹) atTop (nhds 0) := by
        simpa using hinv.const_mul (30 / ((z : ℝ) ^ 2 - 4))
      refine hmul.congr fun M ↦ ?_
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    have hcomp_sqrt : Tendsto (fun M : ℕ ↦ Real.sqrt (30 / (((z : ℝ) ^ 2 - 4) * (M : ℝ))))
        atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hinner
    simpa only [Real.sqrt_zero] using hcomp_sqrt
  have hcomp := (magnetization_linearization z).comp_tendsto hx_tendsto
  have hx_sq : (fun M : ℕ ↦ (x M) ^ 2) =O[atTop] (fun M : ℕ ↦ (M : ℝ)⁻¹) := by
    have hmul : (fun M : ℕ ↦ (30 / ((z : ℝ) ^ 2 - 4)) * (M : ℝ)⁻¹)
        =O[atTop] (fun M : ℕ ↦ (M : ℝ)⁻¹) :=
      (isBigO_refl _ _).const_mul_left _
    refine hmul.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp [x]
    rw [Real.sq_sqrt (by positivity), div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  refine (hcomp.trans hx_sq).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with M hM
  dsimp [Function.comp_def, x]
  rw [(marginal_asymptotic_coeffs hz3 hM).2]

end Papers.arxiv_2103_11819
