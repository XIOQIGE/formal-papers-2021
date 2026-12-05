module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPAsymptotics

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Beardwood–Halton–Hammersley on Measurable Subsets of `[0, 1]²`

This module upgrades almost-sure BHH convergence from squares (`TSPAsymptotics.lean`) to:

1. Finite pairwise-disjoint unions of half-open squares inside `[0, 1]²`.
2. Arbitrary measurable subsets `A ⊆ [0, 1]²`, via outer regularity, inner dyadic exhaustion,
   and the strong law of large numbers on symmetric-difference points. This is used both for
   general-domain BHH (`TSPGeneralDomain.lean`) and for Voronoi cells in multi-depot CVRP.

## Main results

- `tspCost_disjointSquares_tendsto_ae`: a.s. BHH convergence on finite pairwise-disjoint unions
  of half-open squares in `[0, 1]²`.
- `tspCost_subset_unitSquare_tendsto_ae`: a.s. BHH convergence on any measurable `A ⊆ [0, 1]²`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Nat Pointwise

public section

namespace Papers.arxiv_2109_06958

section DisjointSquaresAndMeasurableSubsets

/-- Finite sum of convergent real sequences converges to the sum of their limits. -/
private theorem tendsto_finset_sum_real {ι : Type*} (J : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ j ∈ J, Tendsto (f j) atTop (𝓝 (l j))) :
    Tendsto (fun n ↦ ∑ j ∈ J, f j n) atTop (𝓝 (∑ j ∈ J, l j)) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd := h1.add h2
    simp_rw [Finset.sum_insert ha]
    exact hadd

/-- Merging finitely many finite sets inside `[0, 1]²` adds at most `4 * J.card` to `tspCost`. -/
private theorem tspCost_biUnion_le_unitSquare {ι : Type*} (J : Finset ι)
    (F : ι → Finset Plane) (hsub : ∀ j ∈ J, ∀ p ∈ F j, p ∈ unitSquare) :
    tspCost (J.biUnion F) ≤ (∑ j ∈ J, tspCost (F j)) + 4 * (J.card : ℝ) := by
  classical
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu : ∀ p : Plane, p ∈ unitSquare → p ∈ uRect.toSet := fun p hp ↦ by
    rw [mem_unitSquare_iff] at hp; rw [Rect.mem_toSet_iff]; simpa [uRect] using hp
  induction J using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : ∀ p ∈ F a, p ∈ uRect.toSet := fun p hp ↦
      hu p (hsub a (Finset.mem_insert_self a s) p hp)
    have h2 : ∀ p ∈ s.biUnion F, p ∈ uRect.toSet := fun p hp ↦ by
      obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
      exact hu p (hsub j (Finset.mem_insert_of_mem hj) p hpj)
    have hm := tspCost_union_le_rect h1 h2
    have hih := ih (fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
    have hwh : 2 * (uRect.w + uRect.h) = 4 := by dsimp only [uRect]; norm_num
    push_cast
    linarith

/-- Almost-sure BHH convergence on any finite pairwise-disjoint union of half-open squares
inside `[0, 1]²`. -/
theorem tspCost_disjointSquares_tendsto_ae {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    (J : Finset ι) (Q : ι → Rect)
    (hsq : ∀ j ∈ J, (Q j).w = (Q j).h)
    (hw : ∀ j ∈ J, 0 < (Q j).w)
    (hQsub : ∀ j ∈ J, (Q j).toSet ⊆ unitSquare)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (Q j₁).halfOpen (Q j₂).halfOpen) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
          tspCost (@Finset.filter Plane (· ∈ ⋃ j ∈ J, (Q j).halfOpen) (Classical.decPred _)
            (sampleFinset X n ω)) /
            Real.sqrt (n : ℝ))
        atTop (𝓝 (tspBeta * volume.real (⋃ j ∈ J, (Q j).halfOpen))) := by
  classical
  have hvol_U : volume.real (⋃ j ∈ J, (Q j).halfOpen) = ∑ j ∈ J, (Q j).area := by
    rw [Measure.real, measure_biUnion_finset
      (fun j₁ hj₁ j₂ hj₂ hne ↦ hdisj j₁ hj₁ j₂ hj₂ hne)
      (fun j _ ↦ (Q j).measurableSet_halfOpen)]
    simp_rw [Rect.volume_halfOpen]
    rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofReal (by rw [Rect.area_eq]; exact mul_nonneg (Q j).hw (Q j).hh)]
  have hae_all : ∀ᵐ ω ∂P, ∀ j ∈ J,
      Tendsto (fun n : ℕ ↦
          tspCost ((sampleFinset X n ω).filter (· ∈ (Q j).halfOpen)) / Real.sqrt (n : ℝ))
        atTop (𝓝 (tspBeta * (Q j).area)) :=
    (ae_ball_iff J.countable_toSet).mpr fun j hj ↦
      tspCost_square_subset_tendsto_ae hX (hsq j hj) (hw j hj) (hQsub j hj)
  filter_upwards [hae_all] with ω hω
  rw [hvol_U, Finset.mul_sum]
  have hsum_lim : Tendsto (fun n : ℕ ↦
        (∑ j ∈ J, tspCost ((sampleFinset X n ω).filter (· ∈ (Q j).halfOpen))) / Real.sqrt (n : ℝ))
      atTop (𝓝 (∑ j ∈ J, tspBeta * (Q j).area)) := by
    have h1 := tendsto_finset_sum_real J hω
    refine h1.congr fun n ↦ by rw [Finset.sum_div]
  have hlo_lim : Tendsto (fun n : ℕ ↦
        ((∑ j ∈ J, tspCost ((sampleFinset X n ω).filter (· ∈ (Q j).halfOpen))) -
          3 * ∑ j ∈ J, (Q j).perim) / Real.sqrt (n : ℝ))
      atTop (𝓝 (∑ j ∈ J, tspBeta * (Q j).area)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (3 * ∑ j ∈ J, (Q j).perim) / Real.sqrt (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hsub := hsum_lim.sub h0
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ by rw [sub_div]
  have hhi_lim : Tendsto (fun n : ℕ ↦
        ((∑ j ∈ J, tspCost ((sampleFinset X n ω).filter (· ∈ (Q j).halfOpen))) +
          4 * (J.card : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 (∑ j ∈ J, tspBeta * (Q j).area)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (4 * (J.card : ℝ)) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hadd := hsum_lim.add h0
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ by rw [add_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hsup := tspCost_disjoint_rects_superadd J Q hdisj
      ((sampleFinset X n ω).filter (· ∈ ⋃ j ∈ J, (Q j).halfOpen))
      (fun j ↦ (sampleFinset X n ω).filter (· ∈ (Q j).halfOpen))
      (fun j hj p hp ↦ by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, Set.mem_biUnion hj hp.2⟩)
      (fun j _ p hp ↦ (Finset.mem_filter.mp hp).2)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hbi : (sampleFinset X n ω).filter (· ∈ ⋃ j ∈ J, (Q j).halfOpen) =
        J.biUnion (fun j ↦ (sampleFinset X n ω).filter (· ∈ (Q j).halfOpen)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_biUnion, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨hp, j, hj, hmem⟩ ↦ ⟨j, hj, hp, hmem⟩, fun ⟨j, hj, hp, hmem⟩ ↦ ⟨hp, j, hj, hmem⟩⟩
    rw [hbi]
    exact tspCost_biUnion_le_unitSquare J _ fun j hj p hp ↦
      hQsub j hj ((Q j).halfOpen_subset_toSet (Finset.mem_filter.mp hp).2)

/-- Every open set `O ⊆ ℝ²` can be approximated from within by a finite pairwise-disjoint dyadic
grid union `U ⊆ O ∩ [0, 1)²` with `volume ((O ∩ [0, 1]²) \ U) < δ`. -/
private theorem exists_dyadic_inner_approx {O : Set Plane} (hO : IsOpen O)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (J : Finset (Fin (2 ^ r) × Fin (2 ^ r))),
      (∀ c ∈ J, (gridRect (2 ^ r) c.1 c.2).toSet ⊆ O) ∧
      volume ((O ∩ unitSquare) \ (⋃ c ∈ J, (gridRect (2 ^ r) c.1 c.2).halfOpen)) <
        ENNReal.ofReal δ := by
  classical
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu_toSet : uRect.toSet = unitSquare := by
    ext p; simp [uRect, Rect.mem_toSet_iff, mem_unitSquare_iff]
  let J : ∀ r : ℕ, Finset (Fin (2 ^ r) × Fin (2 ^ r)) := fun r ↦
    Finset.univ.filter fun c ↦ (gridRect (2 ^ r) c.1 c.2).toSet ⊆ O
  let U : ℕ → Set Plane := fun r ↦ ⋃ c ∈ J r, (gridRect (2 ^ r) c.1 c.2).halfOpen
  have hcell_sub_u : ∀ (r : ℕ) (c : Fin (2 ^ r) × Fin (2 ^ r)),
      (gridRect (2 ^ r) c.1 c.2).halfOpen ⊆ uRect.halfOpen := by
    intro r c p hp
    rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hp
    rw [Rect.mem_halfOpen_iff]
    dsimp only [uRect]
    have hm_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hc1 : (c.1.val : ℝ) + 1 ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast c.1.isLt
    have hc2 : (c.2.val : ℝ) + 1 ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast c.2.isLt
    refine ⟨⟨le_trans (by positivity) hp.1.1, lt_of_lt_of_le hp.1.2 ?_⟩,
      ⟨le_trans (by positivity) hp.2.1, lt_of_lt_of_le hp.2.2 ?_⟩⟩
    · rw [zero_add, ← add_div, div_le_one hm_pos]; exact hc1
    · rw [zero_add, ← add_div, div_le_one hm_pos]; exact hc2
  have hU_sub : ∀ r, U r ⊆ O ∩ uRect.halfOpen := by
    intro r p hp
    obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨(Finset.mem_filter.mp hc).2 ((gridRect (2 ^ r) c.1 c.2).halfOpen_subset_toSet hpc),
      hcell_sub_u r c hpc⟩
  have hU_mono : Monotone U := by
    refine monotone_nat_of_le_succ fun r p hp ↦ ?_
    obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.mp hp
    have hcO : (gridRect (2 ^ r) c.1 c.2).toSet ⊆ O := (Finset.mem_filter.mp hc).2
    rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hpc
    set M : ℝ := ((2 ^ r : ℕ) : ℝ)
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have h2M : ((2 ^ (r + 1) : ℕ) : ℝ) = 2 * M := by dsimp only [M]; push_cast; ring
    let a0 : ℕ := if p 0 < (2 * (c.1.val : ℝ) + 1) / (2 * M) then
      2 * c.1.val else 2 * c.1.val + 1
    let b0 : ℕ := if p 1 < (2 * (c.2.val : ℝ) + 1) / (2 * M) then
      2 * c.2.val else 2 * c.2.val + 1
    have ha_lt : a0 < 2 ^ (r + 1) := by
      dsimp only [a0]; split_ifs <;> [have := c.1.isLt; have := c.1.isLt] <;>
        [rw [pow_succ]; rw [pow_succ]] <;> omega
    have hb_lt : b0 < 2 ^ (r + 1) := by
      dsimp only [b0]; split_ifs <;> [have := c.2.isLt; have := c.2.isLt] <;>
        [rw [pow_succ]; rw [pow_succ]] <;> omega
    let c' : Fin (2 ^ (r + 1)) × Fin (2 ^ (r + 1)) := (⟨a0, ha_lt⟩, ⟨b0, hb_lt⟩)
    have ha0_cast : (a0 : ℝ) = if p 0 < (2 * (c.1.val : ℝ) + 1) / (2 * M) then
        2 * (c.1.val : ℝ) else 2 * (c.1.val : ℝ) + 1 := by
      dsimp only [a0]; split_ifs <;> push_cast <;> rfl
    have hb0_cast : (b0 : ℝ) = if p 1 < (2 * (c.2.val : ℝ) + 1) / (2 * M) then
        2 * (c.2.val : ℝ) else 2 * (c.2.val : ℝ) + 1 := by
      dsimp only [b0]; split_ifs <;> push_cast <;> rfl
    have hdiv_step : ∀ (x : ℝ) (k : ℕ),
        let y : ℝ := if x < (2 * (k : ℝ) + 1) / (2 * M) then 2 * (k : ℝ) else 2 * (k : ℝ) + 1
        (k : ℝ) / M ≤ y / (2 * M) ∧ y / (2 * M) + 1 / (2 * M) ≤ (k : ℝ) / M + 1 / M := by
      intro x k y
      dsimp only [y]
      split_ifs
      · constructor
        · rw [div_le_div_iff₀ hM_pos (by positivity)]; nlinarith
        · rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) hM_pos]; nlinarith
      · constructor
        · rw [div_le_div_iff₀ hM_pos (by positivity)]; nlinarith
        · rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) hM_pos]; nlinarith
    have hc'_sub : (gridRect (2 ^ (r + 1)) c'.1 c'.2).toSet ⊆ (gridRect (2 ^ r) c.1 c.2).toSet := by
      intro q hq
      rw [Rect.mem_toSet_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hq ⊢
      change q 0 ∈ Set.Icc ((a0 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ))
          ((a0 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) + 1 / ((2 ^ (r + 1) : ℕ) : ℝ)) ∧
        q 1 ∈ Set.Icc ((b0 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ))
          ((b0 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) + 1 / ((2 ^ (r + 1) : ℕ) : ℝ)) at hq
      rw [h2M, ha0_cast, hb0_cast] at hq
      have hx := hdiv_step (p 0) c.1.val
      have hy := hdiv_step (p 1) c.2.val
      exact ⟨⟨le_trans hx.1 hq.1.1, le_trans hq.1.2 hx.2⟩,
        ⟨le_trans hy.1 hq.2.1, le_trans hq.2.2 hy.2⟩⟩
    have hmem_step : ∀ (x : ℝ) (k : ℕ),
        x ∈ Set.Ico ((k : ℝ) / M) ((k : ℝ) / M + 1 / M) →
        let y : ℝ := if x < (2 * (k : ℝ) + 1) / (2 * M) then 2 * (k : ℝ) else 2 * (k : ℝ) + 1
        x ∈ Set.Ico (y / (2 * M)) (y / (2 * M) + 1 / (2 * M)) := by
      intro x k hx y
      dsimp only [y]
      split_ifs with hlt
      · refine ⟨?_, ?_⟩
        · have h1 : 2 * (k : ℝ) / (2 * M) = (k : ℝ) / M := by field_simp [hM_pos.ne']
          rw [h1]; exact hx.1
        · rw [← add_div]; exact hlt
      · push Not at hlt
        refine ⟨hlt, ?_⟩
        have h1 : (2 * (k : ℝ) + 1) / (2 * M) + 1 / (2 * M) = (k : ℝ) / M + 1 / M := by
          field_simp [hM_pos.ne']; ring
        rw [h1]; exact hx.2
    have hp_c' : p ∈ (gridRect (2 ^ (r + 1)) c'.1 c'.2).halfOpen := by
      rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h]
      change p 0 ∈ Set.Ico ((a0 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ))
          ((a0 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) + 1 / ((2 ^ (r + 1) : ℕ) : ℝ)) ∧
        p 1 ∈ Set.Ico ((b0 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ))
          ((b0 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) + 1 / ((2 ^ (r + 1) : ℕ) : ℝ))
      rw [h2M, ha0_cast, hb0_cast]
      exact ⟨hmem_step (p 0) c.1.val hpc.1, hmem_step (p 1) c.2.val hpc.2⟩
    exact Set.mem_iUnion₂.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Set.Subset.trans hc'_sub hcO⟩, hp_c'⟩
  have hUnion_eq : ⋃ r : ℕ, U r = O ∩ uRect.halfOpen := by
    refine Set.Subset.antisymm (Set.iUnion_subset hU_sub) fun p ⟨hpO, hpu⟩ ↦ ?_
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO p hpO
    obtain ⟨r, hr⟩ := exists_nat_gt (2 / ρ)
    have h2r_gt : (2 / ρ) < ((2 ^ r : ℕ) : ℝ) :=
      lt_trans hr (by exact_mod_cast Nat.lt_two_pow_self (n := r))
    have hm_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hstep_lt : 2 / ((2 ^ r : ℕ) : ℝ) < ρ := by
      rw [div_lt_iff₀ hm_pos]
      have h1 := (div_lt_iff₀ hρ).mp h2r_gt
      linarith
    rw [Rect.mem_halfOpen_iff] at hpu; dsimp only [uRect] at hpu; rw [zero_add] at hpu
    let i : ℕ := ⌊p 0 * ((2 ^ r : ℕ) : ℝ)⌋₊
    let j : ℕ := ⌊p 1 * ((2 ^ r : ℕ) : ℝ)⌋₊
    have hi_lt : i < 2 ^ r := by
      have : p 0 * ((2 ^ r : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by nlinarith [hpu.1.2]
      exact Nat.floor_lt (by nlinarith [hpu.1.1]) |>.mpr this
    have hj_lt : j < 2 ^ r := by
      have : p 1 * ((2 ^ r : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by nlinarith [hpu.2.2]
      exact Nat.floor_lt (by nlinarith [hpu.2.1]) |>.mpr this
    let c : Fin (2 ^ r) × Fin (2 ^ r) := (⟨i, hi_lt⟩, ⟨j, hj_lt⟩)
    have hp_c : p ∈ (gridRect (2 ^ r) c.1 c.2).halfOpen := by
      rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h]
      refine ⟨⟨(div_le_iff₀ hm_pos).mpr (Nat.floor_le (by nlinarith [hpu.1.1])), ?_⟩,
        ⟨(div_le_iff₀ hm_pos).mpr (Nat.floor_le (by nlinarith [hpu.2.1])), ?_⟩⟩
      · rw [← add_div, lt_div_iff₀ hm_pos]; exact Nat.lt_floor_add_one _
      · rw [← add_div, lt_div_iff₀ hm_pos]; exact Nat.lt_floor_add_one _
    have hc_sub : (gridRect (2 ^ r) c.1 c.2).toSet ⊆ O := fun q hq ↦ by
      refine hball ?_
      rw [Metric.mem_ball]
      have hdist := (gridRect (2 ^ r) c.1 c.2).dist_le_add_of_mem hq
        ((gridRect (2 ^ r) c.1 c.2).halfOpen_subset_toSet hp_c)
      rw [gridRect_w, gridRect_h] at hdist
      have : 1 / ((2 ^ r : ℕ) : ℝ) + 1 / ((2 ^ r : ℕ) : ℝ) = 2 / ((2 ^ r : ℕ) : ℝ) := by ring
      linarith
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion₂.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_sub⟩, hp_c⟩⟩
  have htend : Tendsto (fun r ↦ volume (U r)) atTop (𝓝 (volume (O ∩ uRect.halfOpen))) := by
    rw [← hUnion_eq]
    exact tendsto_measure_iUnion_atTop hU_mono
  have hfin : volume (O ∩ uRect.halfOpen) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
      (measure_mono (Set.Subset.trans Set.inter_subset_right
        (hu_toSet ▸ uRect.halfOpen_subset_toSet)))
  have htend_real : Tendsto (fun r ↦ (volume (U r)).toReal) atTop
      (𝓝 (volume (O ∩ uRect.halfOpen)).toReal) :=
    (ENNReal.continuousAt_toReal hfin).tendsto.comp htend
  have hev := (Metric.tendsto_atTop.mp htend_real) δ hδ
  obtain ⟨r, hr⟩ := hev
  refine ⟨r, J r, fun c hc ↦ (Finset.mem_filter.mp hc).2, ?_⟩
  have hU_meas : MeasurableSet (U r) :=
    Finset.measurableSet_biUnion (J r) fun c _ ↦ (gridRect (2 ^ r) c.1 c.2).measurableSet_halfOpen
  have hae_diff : ((O ∩ unitSquare) \ U r : Set Plane) =ᵐ[volume]
      ((O ∩ uRect.halfOpen) \ U r : Set Plane) := by
    rw [MeasureTheory.ae_eq_set]
    have hsub : (O ∩ uRect.halfOpen) \ U r ⊆ (O ∩ unitSquare) \ U r :=
      Set.sdiff_subset_sdiff_left
        (Set.inter_subset_inter_right O (hu_toSet ▸ uRect.halfOpen_subset_toSet))
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
    refine measure_mono_null (show ((O ∩ unitSquare) \ U r) \ ((O ∩ uRect.halfOpen) \ U r) ⊆
        uRect.toSet \ uRect.halfOpen from fun p ⟨⟨⟨hpO, hpu⟩, hpU⟩, hnot⟩ ↦
      ⟨hu_toSet ▸ hpu, fun hph ↦ hnot ⟨⟨hpO, hph⟩, hpU⟩⟩) ?_
    have hvol1 : volume uRect.halfOpen = 1 := by
      rw [Rect.volume_halfOpen, Rect.area_eq]; simp [uRect]
    rw [measure_sdiff uRect.halfOpen_subset_toSet uRect.measurableSet_halfOpen.nullMeasurableSet
      (by rw [hvol1]; exact ENNReal.one_ne_top), uRect.volume_toSet, uRect.volume_halfOpen,
      tsub_self]
  rw [measure_congr hae_diff,
    measure_sdiff (hU_sub r) hU_meas.nullMeasurableSet
      (ne_top_of_le_ne_top hfin (measure_mono (hU_sub r)))]
  have hUr_le : volume (U r) ≤ volume (O ∩ uRect.halfOpen) := measure_mono (hU_sub r)
  have hUr_ne : volume (U r) ≠ ⊤ := ne_top_of_le_ne_top hfin hUr_le
  have hdist := hr r le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (ENNReal.toReal_mono hfin hUr_le))] at hdist
  have htsub_eq : volume (O ∩ uRect.halfOpen) - volume (U r) =
      ENNReal.ofReal ((volume (O ∩ uRect.halfOpen)).toReal - (volume (U r)).toReal) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      ENNReal.ofReal_toReal hUr_ne]
  rw [htsub_eq]
  exact ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr hdist

/-- Almost-sure Beardwood–Halton–Hammersley convergence on any measurable subset `A ⊆ [0, 1]²`:
`tspCost ((sampleFinset X n ω).filter (· ∈ A)) / √n → tspBeta * volume.real A` almost surely. -/
theorem tspCost_subset_unitSquare_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {A : Set Plane} (hA : MeasurableSet A) (hAsub : A ⊆ unitSquare) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
          tspCost (@Finset.filter Plane (· ∈ A) (Classical.decPred _) (sampleFinset X n ω)) /
            Real.sqrt (n : ℝ))
        atTop (𝓝 (tspBeta * volume.real A)) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have hInd : iIndepFun X P := (isUniformIID_iff.mp hX).2.1
  have hLaw : ∀ i, HasLaw (X i) (uniformMeasure unitSquare) P := (isUniformIID_iff.mp hX).2.2
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hAsub)
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu_toSet : uRect.toSet = unitSquare := by
    ext p; simp [uRect, Rect.mem_toSet_iff, mem_unitSquare_iff]
  have heps : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      |tspCost ((sampleFinset X n ω).filter (· ∈ A)) / Real.sqrt (n : ℝ) -
        tspBeta * volume.real A| < 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m
    set ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    set δ : ℝ := min (ε ^ 2 / 400) (ε / 40)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨O, hAO, hO_open, hO_vol⟩ :=
      Set.exists_isOpen_lt_add A hA_fin (ENNReal.ofReal_pos.mpr hδ).ne'
    obtain ⟨r, J, hJ_sub, hU_diff⟩ := exists_dyadic_inner_approx hO_open hδ
    let Q : Fin (2 ^ r) × Fin (2 ^ r) → Rect := fun c ↦ gridRect (2 ^ r) c.1 c.2
    let U : Set Plane := ⋃ c ∈ J, (Q c).halfOpen
    have hQ_sub : ∀ c ∈ J, (Q c).toSet ⊆ unitSquare := fun c _ p hp ↦ by
      rw [Rect.mem_toSet_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hp
      rw [mem_unitSquare_iff]
      have hm_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hc1 : (c.1.val : ℝ) + 1 ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast c.1.isLt
      have hc2 : (c.2.val : ℝ) + 1 ≤ ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast c.2.isLt
      exact ⟨⟨le_trans (by positivity) hp.1.1,
          le_trans hp.1.2 (by rw [← add_div, div_le_one hm_pos]; exact hc1)⟩,
        ⟨le_trans (by positivity) hp.2.1,
          le_trans hp.2.2 (by rw [← add_div, div_le_one hm_pos]; exact hc2)⟩⟩
    have hU_sub_unit : U ⊆ unitSquare := fun p hp ↦ by
      obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.mp hp
      exact hQ_sub c hc ((Q c).halfOpen_subset_toSet hpc)
    have hU_sub_O : U ⊆ O := fun p hp ↦ by
      obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.mp hp
      exact hJ_sub c hc ((Q c).halfOpen_subset_toSet hpc)
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion J fun c _ ↦ (Q c).measurableSet_halfOpen
    -- Bound the symmetric difference `D = (A \ U) ∪ (U \ A)` in volume by `2 * δ`.
    let D : Set Plane := (A \ U) ∪ (U \ A)
    have hD_meas : MeasurableSet D := (hA.diff hU_meas).union (hU_meas.diff hA)
    have hD_sub_unit : D ⊆ unitSquare := Set.union_subset
      (Set.Subset.trans Set.sdiff_subset hAsub) (Set.Subset.trans Set.sdiff_subset hU_sub_unit)
    have hD_vol_lt : volume.real D < 2 * δ := by
      have h1 : volume (A \ U) ≤ volume ((O ∩ unitSquare) \ U) :=
        measure_mono fun p ⟨hpA, hpU⟩ ↦ ⟨⟨hAO hpA, hAsub hpA⟩, hpU⟩
      have h2 : volume (U \ A) < ENNReal.ofReal δ := by
        have hsub : U \ A ⊆ O \ A := Set.sdiff_subset_sdiff_left hU_sub_O
        have hle : volume (O \ A) < ENNReal.ofReal δ := by
          rw [measure_sdiff hAO hA.nullMeasurableSet hA_fin]
          exact ENNReal.sub_lt_of_lt_add (measure_mono hAO) (by rwa [add_comm] at hO_vol)
        exact lt_of_le_of_lt (measure_mono hsub) hle
      have hD_lt : volume D < ENNReal.ofReal (2 * δ) := by
        calc volume D ≤ volume (A \ U) + volume (U \ A) := measure_union_le _ _
          _ < ENNReal.ofReal δ + ENNReal.ofReal δ :=
              ENNReal.add_lt_add (lt_of_le_of_lt h1 hU_diff) h2
          _ = ENNReal.ofReal (2 * δ) := by
              rw [← ENNReal.ofReal_add (le_of_lt hδ) (le_of_lt hδ)]; congr 1; ring
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * δ)]
      exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hD_lt
    have hvol_diff : |volume.real A - volume.real U| < 2 * δ := by
      have hA_le : volume.real A ≤ volume.real U + volume.real D := by
        have hsub : A ⊆ U ∪ D := fun p hpA ↦ by
          by_cases hpU : p ∈ U
          · exact Or.inl hpU
          · exact Or.inr (Or.inl ⟨hpA, hpU⟩)
        have hfinU : volume U ≠ ⊤ := ne_top_of_le_ne_top
          (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hU_sub_unit)
        have hfinD : volume D ≠ ⊤ := ne_top_of_le_ne_top
          (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hD_sub_unit)
        have hm : volume A ≤ volume U + volume D :=
          le_trans (measure_mono hsub) (measure_union_le U D)
        simpa [Measure.real, ENNReal.toReal_add hfinU hfinD] using
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinU, hfinD⟩) hm
      have hU_le : volume.real U ≤ volume.real A + volume.real D := by
        have hsub : U ⊆ A ∪ D := fun p hpU ↦ by
          by_cases hpA : p ∈ A
          · exact Or.inl hpA
          · exact Or.inr (Or.inr ⟨hpU, hpA⟩)
        have hfinD : volume D ≠ ⊤ := ne_top_of_le_ne_top
          (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hD_sub_unit)
        have hm : volume U ≤ volume A + volume D :=
          le_trans (measure_mono hsub) (measure_union_le A D)
        simpa [Measure.real, ENNReal.toReal_add hA_fin hfinD] using
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_fin, hfinD⟩) hm
      rw [abs_lt]; constructor <;> linarith
    -- SLLN on `1_{X i ∈ D}`.
    let Y : ℕ → Ω → ℝ := fun i ω ↦ D.indicator (1 : Plane → ℝ) (X i ω)
    have hY_meas : Measurable (D.indicator (1 : Plane → ℝ)) :=
      measurable_const.indicator hD_meas
    have hY_int : Integrable (Y 0) P :=
      Integrable.of_bound (hY_meas.comp_aemeasurable (hLaw 0).aemeasurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Y]; by_cases h : X 0 ω ∈ D <;> simp [h])
    have hY_mean : P[Y 0] = volume.real D := by
      have h1 : ∫ ω, D.indicator (1 : Plane → ℝ) (X 0 ω) ∂P =
          ∫ p, D.indicator (1 : Plane → ℝ) p ∂uniformMeasure unitSquare := by
        rw [← (hLaw 0).map_eq, integral_map (hLaw 0).aemeasurable hY_meas.aestronglyMeasurable]
      rw [h1, integral_indicator_one hD_meas, uniformMeasure_unitSquare,
        Measure.real, Measure.restrict_apply hD_meas, Set.inter_eq_left.mpr hD_sub_unit]
      rfl
    have hY_indep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) P) := fun i j hij ↦
      (hInd.indepFun hij).comp hY_meas hY_meas
    have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
      { aemeasurable_fst := hY_meas.comp_aemeasurable (hLaw i).aemeasurable
        aemeasurable_snd := hY_meas.comp_aemeasurable (hLaw 0).aemeasurable
        map_eq := by
          change P.map (D.indicator (1 : Plane → ℝ) ∘ X i) =
            P.map (D.indicator (1 : Plane → ℝ) ∘ X 0)
          rw [← AEMeasurable.map_map_of_aemeasurable hY_meas.aemeasurable (hLaw i).aemeasurable,
            ← AEMeasurable.map_map_of_aemeasurable hY_meas.aemeasurable (hLaw 0).aemeasurable,
            (hLaw i).map_eq, (hLaw 0).map_eq] }
    have hslln := ProbabilityTheory.strong_law_ae_real Y hY_int hY_indep hY_ident
    rw [hY_mean] at hslln
    have hdisj_Q : ∀ c₁ ∈ J, ∀ c₂ ∈ J, c₁ ≠ c₂ → Disjoint (Q c₁).halfOpen (Q c₂).halfOpen := by
      intro c₁ _ c₂ _ hne
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rw [Rect.mem_halfOpen_iff, gridRect_x0, gridRect_w, gridRect_y0, gridRect_h] at hp₁ hp₂
      have hm_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hstep : ∀ {a b : ℕ} {x : ℝ},
          x ∈ Set.Ico ((a : ℝ) / ((2 ^ r : ℕ) : ℝ))
            ((a : ℝ) / ((2 ^ r : ℕ) : ℝ) + 1 / ((2 ^ r : ℕ) : ℝ)) →
          x ∈ Set.Ico ((b : ℝ) / ((2 ^ r : ℕ) : ℝ))
            ((b : ℝ) / ((2 ^ r : ℕ) : ℝ) + 1 / ((2 ^ r : ℕ) : ℝ)) → a = b := by
        intro a b x ha hb
        by_contra hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
          have h2 : (a : ℝ) / ((2 ^ r : ℕ) : ℝ) + 1 / ((2 ^ r : ℕ) : ℝ) ≤
              (b : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
          linarith [ha.2, hb.1]
        · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
          have h2 : (b : ℝ) / ((2 ^ r : ℕ) : ℝ) + 1 / ((2 ^ r : ℕ) : ℝ) ≤
              (a : ℝ) / ((2 ^ r : ℕ) : ℝ) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
          linarith [hb.2, ha.1]
      apply hne
      exact Prod.ext (Fin.ext (hstep hp₁.1 hp₂.1)) (Fin.ext (hstep hp₁.2 hp₂.2))
    have hU_tend := tspCost_disjointSquares_tendsto_ae hX J Q
      (fun c _ ↦ by rw [gridRect_w, gridRect_h])
      (fun c _ ↦ by rw [gridRect_w]; positivity)
      hQ_sub hdisj_Q
    filter_upwards [hU_tend, hslln] with ω hUω hDω
    have hU_ev : ∀ᶠ n : ℕ in atTop,
        |tspCost ((sampleFinset X n ω).filter (· ∈ U)) / Real.sqrt (n : ℝ) -
          tspBeta * volume.real U| < ε / 8 := by
      have h := (Metric.tendsto_atTop.mp hUω) (ε / 8) (by positivity)
      exact Filter.eventually_atTop.mpr (by
        obtain ⟨N, hN⟩ := h
        exact ⟨N, fun n hn ↦ by have h1 := hN n hn; rw [Real.dist_eq] at h1; exact h1⟩)
    have hD_ev : ∀ᶠ n : ℕ in atTop,
        (∑ i ∈ Finset.range n, Y i ω) / (n : ℝ) < 2 * δ := by
      have h := (Metric.tendsto_atTop.mp hDω) (2 * δ - volume.real D) (by linarith)
      exact Filter.eventually_atTop.mpr (by
        obtain ⟨N, hN⟩ := h
        exact ⟨N, fun n hn ↦ by
          have h1 := hN n hn; rw [Real.dist_eq] at h1
          linarith [(abs_lt.mp h1).2]⟩)
    have h10_ev : ∀ᶠ n : ℕ in atTop, (10 : ℝ) / Real.sqrt (n : ℝ) < ε / 8 := by
      have h0 : Tendsto (fun n : ℕ ↦ (10 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h := (Metric.tendsto_atTop.mp h0) (ε / 8) (by positivity)
      exact Filter.eventually_atTop.mpr (by
        obtain ⟨N, hN⟩ := h
        exact ⟨N, fun n hn ↦ by
          have h1 := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
          exact h1⟩)
    filter_upwards [hU_ev, hD_ev, h10_ev, Filter.eventually_ge_atTop 1] with n hUn hDn h10n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hcard_D : (((sampleFinset X n ω).filter (· ∈ D)).card : ℝ) ≤
        ∑ i ∈ Finset.range n, Y i ω := by
      have hsub_img : (sampleFinset X n ω).filter (· ∈ D) ⊆
          ((Finset.range n).filter (fun i ↦ X i ω ∈ D)).image (fun i ↦ X i ω) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨i, hi, rfl⟩ := mem_sampleFinset_iff.mp hp.1
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hp.2⟩, rfl⟩
      have hcard_nat : ((sampleFinset X n ω).filter (· ∈ D)).card ≤
          ((Finset.range n).filter (fun i ↦ X i ω ∈ D)).card :=
        le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
      have hsum_eq : ∑ i ∈ Finset.range n, Y i ω =
          (((Finset.range n).filter (fun i ↦ X i ω ∈ D)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Y]; by_cases h : X i ω ∈ D <;> simp [h]
      rw [hsum_eq]; exact_mod_cast hcard_nat
    have hAU_diff : |tspCost ((sampleFinset X n ω).filter (· ∈ A)) -
        tspCost ((sampleFinset X n ω).filter (· ∈ U))| ≤
        3 * Real.sqrt (((sampleFinset X n ω).filter (· ∈ D)).card : ℝ) + 10 := by
      have hcost_D : tspCost ((sampleFinset X n ω).filter (· ∈ D)) ≤
          3 * Real.sqrt (((sampleFinset X n ω).filter (· ∈ D)).card : ℝ) + 6 :=
        tspCost_unitSquare_le fun p hp ↦ hD_sub_unit (Finset.mem_filter.mp hp).2
      have hA_le_U : tspCost ((sampleFinset X n ω).filter (· ∈ A)) ≤
          tspCost ((sampleFinset X n ω).filter (· ∈ U)) +
            tspCost ((sampleFinset X n ω).filter (· ∈ D)) + 4 := by
        have hsub : (sampleFinset X n ω).filter (· ∈ A) ⊆
            (sampleFinset X n ω).filter (· ∈ U) ∪ (sampleFinset X n ω).filter (· ∈ D) := by
          intro p hp; rw [Finset.mem_filter] at hp
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases h : p ∈ U
          · exact Or.inl ⟨hp.1, h⟩
          · exact Or.inr ⟨hp.1, Or.inl ⟨hp.2, h⟩⟩
        have hm := tspCost_union_le_rect (R := uRect)
          (F₁ := (sampleFinset X n ω).filter (· ∈ U))
          (F₂ := (sampleFinset X n ω).filter (· ∈ D))
          (fun p hp ↦ hu_toSet ▸ hU_sub_unit (Finset.mem_filter.mp hp).2)
          (fun p hp ↦ hu_toSet ▸ hD_sub_unit (Finset.mem_filter.mp hp).2)
        have hwh : 2 * (uRect.w + uRect.h) = 4 := by dsimp only [uRect]; norm_num
        linarith [tspCost_mono hsub]
      have hU_le_A : tspCost ((sampleFinset X n ω).filter (· ∈ U)) ≤
          tspCost ((sampleFinset X n ω).filter (· ∈ A)) +
            tspCost ((sampleFinset X n ω).filter (· ∈ D)) + 4 := by
        have hsub : (sampleFinset X n ω).filter (· ∈ U) ⊆
            (sampleFinset X n ω).filter (· ∈ A) ∪ (sampleFinset X n ω).filter (· ∈ D) := by
          intro p hp; rw [Finset.mem_filter] at hp
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases h : p ∈ A
          · exact Or.inl ⟨hp.1, h⟩
          · exact Or.inr ⟨hp.1, Or.inr ⟨hp.2, h⟩⟩
        have hm := tspCost_union_le_rect (R := uRect)
          (F₁ := (sampleFinset X n ω).filter (· ∈ A))
          (F₂ := (sampleFinset X n ω).filter (· ∈ D))
          (fun p hp ↦ hu_toSet ▸ hAsub (Finset.mem_filter.mp hp).2)
          (fun p hp ↦ hu_toSet ▸ hD_sub_unit (Finset.mem_filter.mp hp).2)
        have hwh : 2 * (uRect.w + uRect.h) = 4 := by dsimp only [uRect]; norm_num
        linarith [tspCost_mono hsub]
      rw [abs_le]; constructor <;> linarith
    have hsqD_div : 3 * Real.sqrt (((sampleFinset X n ω).filter (· ∈ D)).card : ℝ) /
        Real.sqrt (n : ℝ) ≤ 3 * Real.sqrt (2 * δ) := by
      rw [mul_div_assoc, ← Real.sqrt_div (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
      exact le_trans (div_le_div_of_nonneg_right hcard_D (le_of_lt hn_pos)) (le_of_lt hDn)
    have h3sq : 3 * Real.sqrt (2 * δ) ≤ ε / 4 := by
      have hδ1 : δ ≤ ε ^ 2 / 400 := min_le_left _ _
      have h1 : 2 * δ ≤ (ε / 12) ^ 2 := by nlinarith
      have h2 : Real.sqrt (2 * δ) ≤ ε / 12 := by
        calc Real.sqrt (2 * δ) ≤ Real.sqrt ((ε / 12) ^ 2) := Real.sqrt_le_sqrt h1
          _ = ε / 12 := Real.sqrt_sq (by positivity)
      linarith
    have hbeta_diff : |tspBeta * volume.real U - tspBeta * volume.real A| < ε / 4 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg tspBeta_nonneg, abs_sub_comm]
      have hδ2 : δ ≤ ε / 40 := min_le_right _ _
      have hb3 : tspBeta ≤ 3 := tspBeta_le_three
      nlinarith [tspBeta_nonneg]
    have hdiv_diff : |tspCost ((sampleFinset X n ω).filter (· ∈ A)) / Real.sqrt (n : ℝ) -
        tspCost ((sampleFinset X n ω).filter (· ∈ U)) / Real.sqrt (n : ℝ)| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hsq_pos]
      have hle := div_le_div_of_nonneg_right hAU_diff (le_of_lt hsq_pos)
      rw [add_div] at hle
      linarith
    have htri := abs_sub_le
      (tspCost ((sampleFinset X n ω).filter (· ∈ A)) / Real.sqrt (n : ℝ))
      (tspCost ((sampleFinset X n ω).filter (· ∈ U)) / Real.sqrt (n : ℝ))
      (tspBeta * volume.real A)
    have htri2 := abs_sub_le
      (tspCost ((sampleFinset X n ω).filter (· ∈ U)) / Real.sqrt (n : ℝ))
      (tspBeta * volume.real U)
      (tspBeta * volume.real A)
    linarith
  filter_upwards [ae_all_iff.mpr heps] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hω m] with n hn
  rw [Real.dist_eq]
  push_cast at hn
  exact lt_trans hn hm

end DisjointSquaresAndMeasurableSubsets

end Papers.arxiv_2109_06958
