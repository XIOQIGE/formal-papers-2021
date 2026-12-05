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

public import Papers.arxiv_2104_02692.DensityTransfer

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Asymptotic Densities and Block Truncations of Extremal Sets

This module establishes the asymptotic density identities and finite-prefix block truncations for
the two interval-block extremal sets constructed in *Exact Limit Theorems for Restricted Integer
Partitions* (`arXiv:2104.02692v1`) by Asaf Cohen and Asaf Shapira, proved under standard Lean
axioms.

## Main declarations

- **Lower-density extremal set (``)**:
  `Papers.arxiv_2104_02692.lowerAsymptoticDensity_lowerExtremalSet`.
- **Upper-density extremal set block truncations and density (``)**:
  `Papers.arxiv_2104_02692.biUnion_upperExtremalBlock_subset_Icc`,
  `Papers.arxiv_2104_02692.ncard_biUnion_upperExtremalBlock_le`,
  `Papers.arxiv_2104_02692.upperExtremalScale_lt_ceil_succ_of_le_half`,
  `Papers.arxiv_2104_02692.eventually_upperExtremalScale_lt_ceil_succ`,
  `Papers.arxiv_2104_02692.disjoint_biUnion_upperExtremalBlock_of_lt_ceil`,
  `Papers.arxiv_2104_02692.upperExtremalSet_inter_Icc_of_lt_ceil`,
  `Papers.arxiv_2104_02692.upperExtremalSet_inter_Icc_of_le_scale`,
  `Papers.arxiv_2104_02692.upperNaturalDensity_upperExtremalSet`.
- **Non-vacuity witness**:
  `Papers.arxiv_2104_02692.extremalSets_nonvacuity_witness`.

## Source correspondence

- `main.tex` (``, p. 9):
  `lowerAsymptoticDensity_lowerExtremalSet`.
- `main.tex` (``, p. 14):
  `biUnion_upperExtremalBlock_subset_Icc`, `ncard_biUnion_upperExtremalBlock_le`,
  `upperExtremalScale_lt_ceil_succ_of_le_half`, `eventually_upperExtremalScale_lt_ceil_succ`,
  `disjoint_biUnion_upperExtremalBlock_of_lt_ceil`, `upperExtremalSet_inter_Icc_of_lt_ceil`,
  `upperExtremalSet_inter_Icc_of_le_scale`, `upperNaturalDensity_upperExtremalSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition
open Filter ProbabilityTheory Dynamics
open scoped Topology

/-! ### 1. Lower-Density Extremal Set Asymptotic Density -/

section LowerExtremalDensity

private lemma ncard_Icc_cast_eq {a b : ℕ} (hab : a ≤ b) :
    ((Set.Icc a b).ncard : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc,
    Nat.cast_sub (by omega : a ≤ b + 1), Nat.cast_add, Nat.cast_one]
  ring

private lemma tendsto_one_div_sqrt_nat :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma sqrt_mul_natCast_div_eq {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 0 < N) :
    Real.sqrt (c * (N : ℝ)) / (N : ℝ) = Real.sqrt c * ((1 : ℝ) / Real.sqrt (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  rw [Real.sqrt_mul hc]
  calc Real.sqrt c * Real.sqrt (N : ℝ) / (N : ℝ)
      = Real.sqrt c * Real.sqrt (N : ℝ) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
          rw [Real.mul_self_sqrt hN_pos.le]
    _ = Real.sqrt c * ((1 : ℝ) / Real.sqrt (N : ℝ)) := by
          field_simp [hsN]

private lemma floor_mul_lowerExtremalScale_succ_lt {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn₀ : 2 ≤ n₀) (i : ℕ) :
    ⌊α * (lowerExtremalScale n₀ (i + 1) : ℝ)⌋₊ < lowerExtremalScale n₀ (i + 1) := by
  have hpos : (0 : ℝ) < lowerExtremalScale n₀ (i + 1) :=
    Nat.cast_pos.mpr (lowerExtremalScale_pos (by omega) (i + 1))
  have hlt : (⌊α * (lowerExtremalScale n₀ (i + 1) : ℝ)⌋₊ : ℝ) < lowerExtremalScale n₀ (i + 1) :=
    (Nat.floor_le (by positivity)).trans_lt (by nlinarith)
  exact_mod_cast hlt

private lemma lowerExtremalScale_le_floor_succ {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α)
    (hn₀ : 1 / α < (n₀ : ℝ)) (i : ℕ) :
    lowerExtremalScale n₀ i ≤ ⌊α * (lowerExtremalScale n₀ (i + 1) : ℝ)⌋₊ := by
  have h1_le : 1 ≤ α * (n₀ : ℝ) := by linarith [(div_lt_iff₀ hα0).mp hn₀]
  rw [Nat.le_floor_iff (by positivity)]
  cases i with
  | zero =>
    rw [lowerExtremalScale_zero, lowerExtremalScale_one, Nat.cast_one]
    exact h1_le
  | succ j =>
    rw [lowerExtremalScale_succ_succ]
    push_cast
    have hge : (n₀ : ℝ) ≤ (lowerExtremalScale n₀ (j + 1) : ℝ) := by
      exact_mod_cast le_lowerExtremalScale_succ n₀ j
    have h1_le' : 1 ≤ α * (lowerExtremalScale n₀ (j + 1) : ℝ) :=
      h1_le.trans (mul_le_mul_of_nonneg_left hge hα0.le)
    calc (lowerExtremalScale n₀ (j + 1) : ℝ)
        = 1 * (lowerExtremalScale n₀ (j + 1) : ℝ) := (one_mul _).symm
      _ ≤ (α * (lowerExtremalScale n₀ (j + 1) : ℝ)) *
            (lowerExtremalScale n₀ (j + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right h1_le' (Nat.cast_nonneg _)
      _ = α * (lowerExtremalScale n₀ (j + 1) : ℝ) ^ 2 := by ring

private lemma lowerExtremalSet_ncard_ge_of_ge_scale_two {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α)
    (hα1 : α < 1) (hn₀ : 1 / α < (n₀ : ℝ)) {N : ℕ} (hN : lowerExtremalScale n₀ 2 ≤ N) :
    α * (N : ℝ) - Real.sqrt ((1 / α) * (N : ℝ)) ≤
      (prefixCardIcc (lowerExtremalSet α n₀) N : ℝ) := by
  have hn₀2 : 2 ≤ n₀ :=
    Nat.succ_le_of_lt (Nat.one_lt_cast.mp ((one_lt_one_div hα0 hα1).trans hn₀))
  have hmono : StrictMono (lowerExtremalScale n₀) := strictMono_lowerExtremalScale hn₀2
  have hex : ∃ j : ℕ, N < lowerExtremalScale n₀ (j + 1) :=
    ⟨N, (Nat.lt_succ_self N).trans_le (hmono.id_le (N + 1))⟩
  classical
  let j : ℕ := Nat.find hex
  have hj_lt : N < lowerExtremalScale n₀ (j + 1) := Nat.find_spec hex
  have hj_ge2 : 2 ≤ j := by
    by_contra hlt
    have := (hmono.monotone (by omega : j + 1 ≤ 2)).trans hN
    omega
  let m : ℕ := j - 2
  have hm_eq : j = m + 2 := by omega
  have hm_ge : lowerExtremalScale n₀ (m + 2) ≤ N := by
    by_contra hlt
    exact Nat.find_min hex (by omega : m + 1 < j) (Nat.not_le.mp hlt)
  have hm_lt : N < lowerExtremalScale n₀ (m + 3) := by
    simpa only [hm_eq] using hj_lt
  set f₁ : ℕ := lowerExtremalScale n₀ (m + 1)
  set f₂ : ℕ := lowerExtremalScale n₀ (m + 2)
  set f₃ : ℕ := lowerExtremalScale n₀ (m + 3)
  have hf₂_eq : f₂ = f₁ ^ 2 := lowerExtremalScale_succ_succ n₀ m
  have hf₃_eq : f₃ = f₂ ^ 2 := lowerExtremalScale_succ_succ n₀ (m + 1)
  have hf₂_real : (f₂ : ℝ) = (f₁ : ℝ) ^ 2 := by rw [hf₂_eq]; push_cast; rfl
  have hf₃_real : (f₃ : ℝ) = (f₂ : ℝ) ^ 2 := by rw [hf₃_eq]; push_cast; rfl
  have hf₁_pos : 1 ≤ f₁ := lowerExtremalScale_pos (by omega) (m + 1)
  have hf₂_pos : 1 ≤ f₂ := lowerExtremalScale_pos (by omega) (m + 2)
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have h1div_ge1 : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1.le
  have hN_real : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [prefixCardIcc_def]
  by_cases hcase : N ≤ ⌊α * (f₃ : ℝ)⌋₊
  · set u₂ : ℕ := ⌊α * (f₂ : ℝ)⌋₊
    have hle1 : f₁ ≤ u₂ := lowerExtremalScale_le_floor_succ hα0 hn₀ (m + 1)
    have hlt2 : u₂ < f₂ := floor_mul_lowerExtremalScale_succ_lt hα0 hα1 hn₀2 (m + 1)
    have hsub1 : Set.Icc f₁ u₂ ⊆ lowerExtremalSet α n₀ ∩ Set.Icc 1 N := by
      intro x hx
      refine ⟨subset_lowerExtremalSet α n₀ (m + 1) (mem_lowerExtremalBlock_iff.mpr hx),
        hf₁_pos.trans hx.1, hx.2.trans (hlt2.le.trans hm_ge)⟩
    have hsub2 : Set.Icc f₂ N ⊆ lowerExtremalSet α n₀ ∩ Set.Icc 1 N := by
      intro x hx
      refine ⟨subset_lowerExtremalSet α n₀ (m + 2)
          (mem_lowerExtremalBlock_iff.mpr ⟨hx.1, hx.2.trans hcase⟩),
        hf₂_pos.trans hx.1, hx.2⟩
    have hdisj : Disjoint (Set.Icc f₁ u₂) (Set.Icc f₂ N) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have := hx1.2
      have := hx2.1
      omega
    have hcard_union :
        (Set.Icc f₁ u₂).ncard + (Set.Icc f₂ N).ncard ≤
          (lowerExtremalSet α n₀ ∩ Set.Icc 1 N).ncard := by
      rw [← Set.ncard_union_eq hdisj (Set.finite_Icc f₁ u₂) (Set.finite_Icc f₂ N)]
      exact Set.ncard_le_ncard (Set.union_subset hsub1 hsub2)
        ((Set.finite_Icc 1 N).inter_of_right _)
    have hcard_real :
        ((Set.Icc f₁ u₂).ncard : ℝ) + ((Set.Icc f₂ N).ncard : ℝ) ≤
          ((lowerExtremalSet α n₀ ∩ Set.Icc 1 N).ncard : ℝ) := by
      exact_mod_cast hcard_union
    rw [ncard_Icc_cast_eq hle1, ncard_Icc_cast_eq hm_ge] at hcard_real
    have hu₂_gt : α * (f₂ : ℝ) - 1 < (u₂ : ℝ) := Nat.sub_one_lt_floor _
    have hf₂_le_N : (f₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm_ge
    have hf₁_le_sq : (f₁ : ℝ) ≤ Real.sqrt ((1 / α) * (N : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg f₁), ← hf₂_real]
      exact Real.sqrt_le_sqrt (hf₂_le_N.trans (le_mul_of_one_le_left hN_real h1div_ge1))
    nlinarith
  · have hlt_N : ⌊α * (f₃ : ℝ)⌋₊ < N := Nat.lt_of_not_ge hcase
    set u₃ : ℕ := ⌊α * (f₃ : ℝ)⌋₊
    have hle2 : f₂ ≤ u₃ := lowerExtremalScale_le_floor_succ hα0 hn₀ (m + 2)
    have hsub2 : Set.Icc f₂ u₃ ⊆ lowerExtremalSet α n₀ ∩ Set.Icc 1 N := by
      intro x hx
      refine ⟨subset_lowerExtremalSet α n₀ (m + 2) (mem_lowerExtremalBlock_iff.mpr hx),
        hf₂_pos.trans hx.1, hx.2.trans hlt_N.le⟩
    have hcard_real :
        ((Set.Icc f₂ u₃).ncard : ℝ) ≤
          ((lowerExtremalSet α n₀ ∩ Set.Icc 1 N).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub2 ((Set.finite_Icc 1 N).inter_of_right _)
    rw [ncard_Icc_cast_eq hle2] at hcard_real
    have hu₃_gt : α * (f₃ : ℝ) - 1 < (u₃ : ℝ) := Nat.sub_one_lt_floor _
    have hf₃_gt_N : (N : ℝ) < (f₃ : ℝ) := by exact_mod_cast hm_lt
    have hαf₃_lt : α * (f₃ : ℝ) < (N : ℝ) := by
      have : (u₃ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt_N
      linarith
    have hf₂_le_sq : (f₂ : ℝ) ≤ Real.sqrt ((1 / α) * (N : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg f₂), ← hf₃_real]
      refine Real.sqrt_le_sqrt ?_
      rw [one_div_mul_eq_div, le_div_iff₀ hα0]
      linarith
    nlinarith

/-- For $0 < \alpha < 1$ and $1 / \alpha < n_0$, the doubly-exponential block set
`lowerExtremalSet α n₀` has lower asymptotic density equal to $\alpha$. -/
theorem lowerAsymptoticDensity_lowerExtremalSet {α : ℝ} {n₀ : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn₀ : 1 / α < (n₀ : ℝ)) :
    ProbabilityTheory.lowerAsymptoticDensity (lowerExtremalSet α n₀) = α := by
  have hn₀2 : 2 ≤ n₀ :=
    Nat.succ_le_of_lt (Nat.one_lt_cast.mp ((one_lt_one_div hα0 hα1).trans hn₀))
  have hmono : StrictMono (lowerExtremalScale n₀) := strictMono_lowerExtremalScale hn₀2
  rw [lowerAsymptoticDensity_eq_liminf_prefixCardIcc]
  apply le_antisymm
  · let seq : ℕ → ℕ := fun k ↦ lowerExtremalScale n₀ (k + 2) - 1
    have hseq_mono : StrictMono seq := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have h1 : 1 ≤ lowerExtremalScale n₀ (k + 2) := lowerExtremalScale_pos (by omega) (k + 2)
      have h2 : 1 ≤ lowerExtremalScale n₀ (k + 3) := lowerExtremalScale_pos (by omega) (k + 3)
      have hlt : lowerExtremalScale n₀ (k + 2) < lowerExtremalScale n₀ (k + 3) :=
        hmono (by omega : k + 2 < k + 3)
      dsimp only [seq]
      rw [show k + 1 + 2 = k + 3 by omega]
      omega
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop Filter.atTop := hseq_mono.tendsto_atTop
    let u : ℕ → ℝ := fun k ↦ α + α / (seq k : ℝ)
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds α) := by
      have hdiv : Filter.Tendsto (fun k ↦ α / (seq k : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hseq_tendsto)
      simpa only [u, add_zero] using tendsto_const_nhds.add hdiv
    have hev : ∀ k : ℕ,
        (prefixCardIcc (lowerExtremalSet α n₀) (seq k) : ℝ) / (seq k : ℝ) ≤ u k := by
      intro k
      have hf_ge4 : 4 ≤ lowerExtremalScale n₀ (k + 2) := by
        have h2 : 2 ≤ k + 2 := Nat.le_add_left 2 k
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ n₀ ^ 2 := Nat.pow_le_pow_left hn₀2 2
          _ = lowerExtremalScale n₀ 2 := by rw [lowerExtremalScale_succ]; norm_num
          _ ≤ lowerExtremalScale n₀ (k + 2) := hmono.monotone h2
      have hseq_pos : 0 < seq k := by dsimp only [seq]; omega
      have hseq_pos_r : (0 : ℝ) < (seq k : ℝ) := Nat.cast_pos.mpr hseq_pos
      have hsub : lowerExtremalSet α n₀ ∩ Set.Icc 1 (seq k) ⊆
          Set.Icc 1 ⌊α * (lowerExtremalScale n₀ (k + 2) : ℝ)⌋₊ := by
        intro x ⟨hxA, hx1, hxN⟩
        obtain ⟨j, hj⟩ := mem_lowerExtremalSet_iff.mp hxA
        obtain ⟨hj_lo, hj_hi⟩ := mem_lowerExtremalBlock_iff.mp hj
        have hj_le : j ≤ k + 1 := by
          by_contra hgt
          have : lowerExtremalScale n₀ (k + 2) ≤ lowerExtremalScale n₀ j :=
            hmono.monotone (by omega)
          dsimp only [seq] at hxN
          omega
        refine ⟨hx1, hj_hi.trans (Nat.floor_mono ?_)⟩
        exact mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (hmono.monotone (Nat.succ_le_succ hj_le))) hα0.le
      have hcard_le : (prefixCardIcc (lowerExtremalSet α n₀) (seq k) : ℝ) ≤
          α * ((seq k : ℝ) + 1) := by
        rw [prefixCardIcc_def]
        have hnc : ((lowerExtremalSet α n₀ ∩ Set.Icc 1 (seq k)).ncard : ℝ) ≤
            (⌊α * (lowerExtremalScale n₀ (k + 2) : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast (Set.ncard_le_ncard hsub (Set.finite_Icc 1 _)).trans
            (by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega)
        have hf_eq : (lowerExtremalScale n₀ (k + 2) : ℝ) = (seq k : ℝ) + 1 := by
          dsimp only [seq]
          rw [Nat.cast_sub (by omega : 1 ≤ lowerExtremalScale n₀ (k + 2)), Nat.cast_one]
          ring
        calc ((lowerExtremalSet α n₀ ∩ Set.Icc 1 (seq k)).ncard : ℝ)
            ≤ (⌊α * (lowerExtremalScale n₀ (k + 2) : ℝ)⌋₊ : ℝ) := hnc
          _ ≤ α * (lowerExtremalScale n₀ (k + 2) : ℝ) := Nat.floor_le (by positivity)
          _ = α * ((seq k : ℝ) + 1) := by rw [hf_eq]
      calc (prefixCardIcc (lowerExtremalSet α n₀) (seq k) : ℝ) / (seq k : ℝ)
          ≤ (α * ((seq k : ℝ) + 1)) / (seq k : ℝ) :=
            div_le_div_of_nonneg_right hcard_le hseq_pos_r.le
        _ = u k := by dsimp only [u]; field_simp [hseq_pos_r.ne']
    have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) (Filter.map seq Filter.atTop)
        (fun N : ℕ ↦ (prefixCardIcc (lowerExtremalSet α n₀) N : ℝ) / (N : ℝ)) := by
      refine Filter.isCoboundedUnder_ge_of_eventually_le (Filter.map seq Filter.atTop) (x := 1) ?_
      rw [Filter.eventually_map]
      exact Filter.Eventually.of_forall fun k ↦ prefixCardIcc_div_le_one _ (seq k)
    calc Filter.liminf
          (fun N : ℕ ↦ (prefixCardIcc (lowerExtremalSet α n₀) N : ℝ) / (N : ℝ)) Filter.atTop
        ≤ Filter.liminf
            (fun k ↦ (prefixCardIcc (lowerExtremalSet α n₀) (seq k) : ℝ) / (seq k : ℝ))
            Filter.atTop :=
          hseq_tendsto.liminf_le_liminf_comp hcobdd
            (Filter.isBoundedUnder_of ⟨0, prefixCardIcc_div_nonneg _⟩)
      _ ≤ Filter.liminf u Filter.atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hev)
            (isBoundedUnder_ge_prefixCardIcc_div_comp _ seq) hu_lim.isCoboundedUnder_ge
      _ = α := hu_lim.liminf_eq
  · let w : ℕ → ℝ := fun N ↦ α - Real.sqrt (1 / α) * ((1 : ℝ) / Real.sqrt (N : ℝ))
    have hw_lim : Filter.Tendsto w Filter.atTop (nhds α) := by
      have hmul : Filter.Tendsto
          (fun N : ℕ ↦ Real.sqrt (1 / α) * ((1 : ℝ) / Real.sqrt (N : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_one_div_sqrt_nat.const_mul (Real.sqrt (1 / α))
      simpa only [w, sub_zero] using tendsto_const_nhds.sub hmul
    have hev : ∀ᶠ N : ℕ in Filter.atTop,
        w N ≤ (prefixCardIcc (lowerExtremalSet α n₀) N : ℝ) / (N : ℝ) := by
      refine (Filter.eventually_ge_atTop (max 1 (lowerExtremalScale n₀ 2))).mono fun N hN ↦ ?_
      have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
      have hN2 : lowerExtremalScale n₀ 2 ≤ N := (le_max_right _ _).trans hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hge := lowerExtremalSet_ncard_ge_of_ge_scale_two hα0 hα1 hn₀ hN2
      calc w N = (α * (N : ℝ) - Real.sqrt ((1 / α) * (N : ℝ))) / (N : ℝ) := by
            dsimp only [w]
            rw [sub_div, mul_div_cancel_right₀ _ hN_pos.ne',
              sqrt_mul_natCast_div_eq (by positivity) hN1]
        _ ≤ (prefixCardIcc (lowerExtremalSet α n₀) N : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right hge hN_pos.le
    calc α = Filter.liminf w Filter.atTop := hw_lim.liminf_eq.symm
      _ ≤ Filter.liminf
            (fun N : ℕ ↦ (prefixCardIcc (lowerExtremalSet α n₀) N : ℝ) / (N : ℝ)) Filter.atTop :=
          Filter.liminf_le_liminf hev hw_lim.isBoundedUnder_ge
            (Filter.isCoboundedUnder_ge_of_le Filter.atTop (prefixCardIcc_div_le_one _))

end LowerExtremalDensity

/-! ### 2. Upper-Density Extremal Set Block Truncations and Upper Density -/

section UpperExtremalDensity

private lemma two_mul_le_two_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m => rw [pow_succ]; omega

private lemma sq_le_two_mul_two_pow (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    have h2 : 2 * n ≤ 2 ^ n := two_mul_le_two_pow n
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ 2 n]
    nlinarith

private lemma ceil_le_upperExtremalScale {β : ℝ} (hβ0 : 0 < β) (i : ℕ) :
    ⌈(1 - β) * (upperExtremalScale β i : ℝ) + 1⌉₊ ≤ upperExtremalScale β i := by
  rw [Nat.ceil_le]
  have h0 : 1 / β ≤ (upperExtremalScale β 0 : ℝ) := by
    rw [upperExtremalScale_zero]; exact Nat.le_ceil (1 / β)
  have hi : (upperExtremalScale β 0 : ℝ) ≤ (upperExtremalScale β i : ℝ) :=
    Nat.cast_le.mpr ((strictMono_upperExtremalScale β).monotone (Nat.zero_le i))
  have h1_le : 1 ≤ β * (upperExtremalScale β i : ℝ) := by
    linarith [(div_le_iff₀ hβ0).mp (h0.trans hi)]
  linarith

private lemma ceil_upperExtremalScale_mono {β : ℝ} (hβ1 : β < 1) {i j : ℕ} (hij : i ≤ j) :
    ⌈(1 - β) * (upperExtremalScale β i : ℝ) + 1⌉₊ ≤
      ⌈(1 - β) * (upperExtremalScale β j : ℝ) + 1⌉₊ := by
  refine Nat.ceil_mono ?_
  have h1mβ : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
  have hsc : (upperExtremalScale β i : ℝ) ≤ (upperExtremalScale β j : ℝ) :=
    Nat.cast_le.mpr ((strictMono_upperExtremalScale β).monotone hij)
  nlinarith

/-- For $\beta < 1$ and $t \in \mathbb{N}$, the union of the first $t + 1$ blocks of
`upperExtremalSet β` is contained in $\{1, \dots, \mathrm{upperExtremalScale}(\beta, t)\}$. -/
theorem biUnion_upperExtremalBlock_subset_Icc {β : ℝ} (hβ1 : β < 1) (t : ℕ) :
    (⋃ r ∈ Finset.range (t + 1), upperExtremalBlock β r) ⊆
      Set.Icc 1 (upperExtremalScale β t) := by
  intro k hk
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hk
  obtain ⟨r, hr, hkr⟩ := hk
  obtain ⟨hk_lo, hk_hi⟩ := mem_upperExtremalBlock_iff.mp hkr
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have h1_le : 1 ≤ ⌈(1 - β) * (upperExtremalScale β r : ℝ) + 1⌉₊ :=
    Nat.ceil_pos.mpr (by positivity)
  refine ⟨h1_le.trans hk_lo, hk_hi.trans ?_⟩
  exact (strictMono_upperExtremalScale β).monotone (Nat.le_of_lt_succ hr)

/-- For $\beta < 1$ and $t \in \mathbb{N}$, the union of the first $t + 1$ blocks of
`upperExtremalSet β` has at most $\mathrm{upperExtremalScale}(\beta, t)$ elements. -/
theorem ncard_biUnion_upperExtremalBlock_le {β : ℝ} (hβ1 : β < 1) (t : ℕ) :
    (⋃ r ∈ Finset.range (t + 1), upperExtremalBlock β r).ncard ≤ upperExtremalScale β t :=
  (Set.ncard_le_ncard (biUnion_upperExtremalBlock_subset_Icc hβ1 t)
    (Set.finite_Icc 1 (upperExtremalScale β t))).trans
    (by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega)

/-- When $\beta \le 1 / 2$, consecutive blocks of `upperExtremalSet β` are separated at every
index $i \in \mathbb{N}$:
$\mathrm{upperExtremalScale}(\beta, i) <
\lceil (1 - \beta)\,\mathrm{upperExtremalScale}(\beta, i + 1) + 1 \rceil_+$. -/
theorem upperExtremalScale_lt_ceil_succ_of_le_half {β : ℝ} (hβ : β ≤ 1 / 2) (i : ℕ) :
    upperExtremalScale β i < ⌈(1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1⌉₊ := by
  have h1mβ : 1 / 2 ≤ 1 - β := by linarith
  have hpow : 2 * upperExtremalScale β i ≤ upperExtremalScale β (i + 1) := by
    rw [upperExtremalScale_succ]; exact two_mul_le_two_pow _
  have hpow_r : (2 : ℝ) * (upperExtremalScale β i : ℝ) ≤ (upperExtremalScale β (i + 1) : ℝ) := by
    exact_mod_cast hpow
  have hlt : (upperExtremalScale β i : ℝ) <
      (1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1 := by
    nlinarith [show (0 : ℝ) ≤ (upperExtremalScale β i : ℝ) from Nat.cast_nonneg _]
  exact_mod_cast hlt.trans_le (Nat.le_ceil _)

/-- For every $\beta < 1$, consecutive blocks of `upperExtremalSet β` are separated for all
sufficiently large indices $i$:
$\mathrm{upperExtremalScale}(\beta, i) <
\lceil (1 - \beta)\,\mathrm{upperExtremalScale}(\beta, i + 1) + 1 \rceil_+$. -/
theorem eventually_upperExtremalScale_lt_ceil_succ {β : ℝ} (hβ1 : β < 1) :
    ∀ᶠ i : ℕ in Filter.atTop,
      upperExtremalScale β i < ⌈(1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1⌉₊ := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have ht : Filter.Tendsto (upperExtremalScale β) Filter.atTop Filter.atTop :=
    (strictMono_upperExtremalScale β).tendsto_atTop
  refine (ht.eventually (Filter.eventually_ge_atTop (⌈2 / (1 - β)⌉₊ + 1))).mono fun i hi ↦ ?_
  set k : ℕ := upperExtremalScale β i
  have hk_ge : 2 / (1 - β) ≤ (k : ℝ) :=
    (Nat.le_ceil (2 / (1 - β))).trans (by exact_mod_cast (by omega : ⌈2 / (1 - β)⌉₊ ≤ k))
  have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsq : (k : ℝ) ^ 2 ≤ 2 * (upperExtremalScale β (i + 1) : ℝ) := by
    rw [upperExtremalScale_succ]
    exact_mod_cast sq_le_two_mul_two_pow k
  have h2k_le : 2 * (k : ℝ) ≤ (1 - β) * (k : ℝ) ^ 2 := by
    have hmul : 2 ≤ (1 - β) * (k : ℝ) := by linarith [(div_le_iff₀ h1mβ).mp hk_ge]
    nlinarith
  have hlt : (k : ℝ) < (1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1 := by
    nlinarith
  exact_mod_cast hlt.trans_le (Nat.le_ceil _)

/-- Whenever $\mathrm{upperExtremalScale}(\beta, q) <
\lceil (1 - \beta)\,\mathrm{upperExtremalScale}(\beta, q + 1) + 1 \rceil_+$, the union of blocks
up to index $q$ is disjoint from block $q + 1$. -/
theorem disjoint_biUnion_upperExtremalBlock_of_lt_ceil {β : ℝ} (hβ1 : β < 1) {q : ℕ}
    (hgap : upperExtremalScale β q < ⌈(1 - β) * (upperExtremalScale β (q + 1) : ℝ) + 1⌉₊) :
    Disjoint (⋃ t ∈ Finset.range (q + 1), upperExtremalBlock β t)
      (upperExtremalBlock β (q + 1)) := by
  rw [Set.disjoint_left]
  intro k hk1 hk2
  have hle : k ≤ upperExtremalScale β q := (biUnion_upperExtremalBlock_subset_Icc hβ1 q hk1).2
  have hge : ⌈(1 - β) * (upperExtremalScale β (q + 1) : ℝ) + 1⌉₊ ≤ k :=
    (mem_upperExtremalBlock_iff.mp hk2).1
  omega

/-- Exact finite-prefix truncation of `upperExtremalSet β` when $m$ lies between
$\mathrm{upperExtremalScale}(\beta, q + 1)$ and the lower endpoint of block $q + 2$. -/
theorem upperExtremalSet_inter_Icc_of_lt_ceil {β : ℝ} (hβ1 : β < 1) {q m : ℕ}
    (hm_ge : upperExtremalScale β (q + 1) ≤ m)
    (hm_lt : m < ⌈(1 - β) * (upperExtremalScale β (q + 2) : ℝ) + 1⌉₊) :
    upperExtremalSet β ∩ Set.Icc 1 m =
      (⋃ t ∈ Finset.range (q + 1), upperExtremalBlock β t) ∪ upperExtremalBlock β (q + 1) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  ext x
  simp only [Set.mem_inter_iff, mem_upperExtremalSet_iff, Set.mem_Icc, Set.mem_union,
    Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨⟨r, hxr⟩, hx1, hxm⟩
    have hr_le : r ≤ q + 1 := by
      by_contra hgt
      have hceil_le := ceil_upperExtremalScale_mono hβ1 (by omega : q + 2 ≤ r)
      have hx_ge := (mem_upperExtremalBlock_iff.mp hxr).1
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hr_le) with hr_lt | rfl
    · exact Or.inl ⟨r, hr_lt, hxr⟩
    · exact Or.inr hxr
  · rintro (⟨t, ht, hxt⟩ | hxq1)
    · have hsub := biUnion_upperExtremalBlock_subset_Icc hβ1 q
        (Set.mem_biUnion (Finset.mem_range.mpr ht) hxt)
      exact ⟨⟨t, hxt⟩, hsub.1,
        hsub.2.trans (((strictMono_upperExtremalScale β).monotone (Nat.le_succ q)).trans hm_ge)⟩
    · have h1_le : 1 ≤ ⌈(1 - β) * (upperExtremalScale β (q + 1) : ℝ) + 1⌉₊ :=
        Nat.ceil_pos.mpr (by positivity)
      obtain ⟨hx_lo, hx_hi⟩ := mem_upperExtremalBlock_iff.mp hxq1
      exact ⟨⟨q + 1, hxq1⟩, h1_le.trans hx_lo, hx_hi.trans hm_ge⟩

/-- Exact finite-prefix truncation of `upperExtremalSet β` when
$\mathrm{upperExtremalScale}(\beta, i) \le m \le \mathrm{upperExtremalScale}(\beta, i + 1)$ and
block $i + 2$ starts strictly above $\mathrm{upperExtremalScale}(\beta, i + 1)$. -/
theorem upperExtremalSet_inter_Icc_of_le_scale {β : ℝ} (hβ1 : β < 1) {i m : ℕ}
    (hm_ge : upperExtremalScale β i ≤ m) (hm_le : m ≤ upperExtremalScale β (i + 1))
    (hgap : upperExtremalScale β (i + 1) <
      ⌈(1 - β) * (upperExtremalScale β (i + 2) : ℝ) + 1⌉₊) :
    upperExtremalSet β ∩ Set.Icc 1 m =
      (⋃ t ∈ Finset.range (i + 1), upperExtremalBlock β t) ∪
        (upperExtremalBlock β (i + 1) ∩ Set.Icc 1 m) := by
  ext x
  simp only [Set.mem_inter_iff, mem_upperExtremalSet_iff, Set.mem_Icc, Set.mem_union,
    Set.mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨⟨r, hxr⟩, hx1, hxm⟩
    have hr_le : r ≤ i + 1 := by
      by_contra hgt
      have hceil_le := ceil_upperExtremalScale_mono hβ1 (by omega : i + 2 ≤ r)
      have hx_ge := (mem_upperExtremalBlock_iff.mp hxr).1
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hr_le) with hr_lt | rfl
    · exact Or.inl ⟨r, hr_lt, hxr⟩
    · exact Or.inr ⟨hxr, hx1, hxm⟩
  · rintro (⟨t, ht, hxt⟩ | ⟨hxi1, hx1, hxm⟩)
    · have hsub := biUnion_upperExtremalBlock_subset_Icc hβ1 i
        (Set.mem_biUnion (Finset.mem_range.mpr ht) hxt)
      exact ⟨⟨t, hxt⟩, hsub.1, hsub.2.trans hm_ge⟩
    · exact ⟨⟨i + 1, hxi1⟩, hx1, hxm⟩

private lemma upperExtremalSet_prefixCardIcc_le_eventually {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (prefixCardIcc (upperExtremalSet β) N : ℝ) / (N : ℝ) ≤
        β + Real.sqrt (2 / (1 - β)) * ((1 : ℝ) / Real.sqrt (N : ℝ)) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hmono := strictMono_upperExtremalScale β
  obtain ⟨I₀, hI₀⟩ := Filter.eventually_atTop.mp (eventually_upperExtremalScale_lt_ceil_succ hβ1)
  refine Filter.eventually_atTop.mpr ⟨max 1 (upperExtremalScale β (I₀ + 1) + 1), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_scale : upperExtremalScale β (I₀ + 1) + 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hex : ∃ j : ℕ, N ≤ upperExtremalScale β j := ⟨N, hmono.id_le N⟩
  classical
  let j : ℕ := Nat.find hex
  have hj_spec : N ≤ upperExtremalScale β j := Nat.find_spec hex
  have hj_ge : I₀ + 2 ≤ j := by
    by_contra hlt
    have := hmono.monotone (by omega : j ≤ I₀ + 1)
    omega
  let i : ℕ := j - 1
  have hi_ge : I₀ + 1 ≤ i := by omega
  have hj_eq : j = i + 1 := by omega
  have hi_le : upperExtremalScale β i ≤ N := by
    by_contra hgt
    exact Nat.find_min hex (by omega : i < j) (by omega)
  have hi1_ge : N ≤ upperExtremalScale β (i + 1) := hj_eq ▸ hj_spec
  let Bi : Set ℕ := ⋃ t ∈ Finset.range (i + 1), upperExtremalBlock β t
  have hinter : upperExtremalSet β ∩ Set.Icc 1 N =
      Bi ∪ (upperExtremalBlock β (i + 1) ∩ Set.Icc 1 N) :=
    upperExtremalSet_inter_Icc_of_le_scale hβ1 hi_le hi1_ge (hI₀ (i + 1) (by omega))
  let L : ℕ := ⌈(1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1⌉₊
  have h1_le_L : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  have h1div_ge1 : 1 ≤ 1 / (1 - β) := (one_le_div h1mβ).mpr (by linarith)
  have hcard_le : (prefixCardIcc (upperExtremalSet β) N : ℝ) ≤
      β * (N : ℝ) + Real.sqrt ((2 / (1 - β)) * (N : ℝ)) := by
    rw [prefixCardIcc_def, hinter]
    by_cases hcase : N < L
    · have hempty : upperExtremalBlock β (i + 1) ∩ Set.Icc 1 N = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, mem_upperExtremalBlock_iff, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hxL _
        have : L ≤ x := hxL.1
        omega
      rw [hempty, Set.union_empty]
      let q : ℕ := i - 1
      have hi_eq : i = q + 1 := by omega
      have hBi_eq : Bi = (⋃ t ∈ Finset.range (q + 1), upperExtremalBlock β t) ∪
          upperExtremalBlock β (q + 1) := by
        ext x
        simp only [Bi, hi_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_union]
        constructor
        · rintro ⟨t, ht, hxt⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact Or.inl ⟨t, hlt, hxt⟩
          · exact Or.inr hxt
        · rintro (⟨t, ht, hxt⟩ | hxq1)
          · exact ⟨t, Nat.lt_succ_of_lt ht, hxt⟩
          · exact ⟨q + 1, Nat.lt_succ_self _, hxq1⟩
      have hsub_union : Bi.ncard ≤
          (⋃ t ∈ Finset.range (q + 1), upperExtremalBlock β t).ncard +
            (upperExtremalBlock β (q + 1)).ncard := by
        rw [hBi_eq]; exact Set.ncard_union_le _ _
      have hB_prev : ((⋃ t ∈ Finset.range (q + 1), upperExtremalBlock β t).ncard : ℝ) ≤
          (upperExtremalScale β q : ℝ) :=
        Nat.cast_le.mpr (ncard_biUnion_upperExtremalBlock_le hβ1 q)
      have hceil_q1 := ceil_le_upperExtremalScale hβ0 (q + 1)
      have hB_cur : ((upperExtremalBlock β (q + 1)).ncard : ℝ) ≤
          β * (upperExtremalScale β (q + 1) : ℝ) := by
        rw [upperExtremalBlock_def, ncard_Icc_cast_eq hceil_q1]
        have hceil_ge : (1 - β) * (upperExtremalScale β (q + 1) : ℝ) + 1 ≤
            (⌈(1 - β) * (upperExtremalScale β (q + 1) : ℝ) + 1⌉₊ : ℝ) := Nat.le_ceil _
        linarith
      have hfq1_le_N : (upperExtremalScale β (q + 1) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (hi_eq ▸ hi_le)
      have hfq_sq : (upperExtremalScale β q : ℝ) ≤ Real.sqrt ((2 / (1 - β)) * (N : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hsq_nat : (upperExtremalScale β q : ℝ) ^ 2 ≤
            2 * (upperExtremalScale β (q + 1) : ℝ) := by
          rw [upperExtremalScale_succ]; exact_mod_cast sq_le_two_mul_two_pow _
        have h2_le : (2 : ℝ) ≤ 2 / (1 - β) := by
          calc (2 : ℝ) = 2 * 1 := (mul_one _).symm
            _ ≤ 2 * (1 / (1 - β)) := mul_le_mul_of_nonneg_left h1div_ge1 zero_le_two
            _ = 2 / (1 - β) := by ring
        nlinarith [show (0 : ℝ) ≤ (upperExtremalScale β (q + 1) : ℝ) from Nat.cast_nonneg _]
      have htot : (Bi.ncard : ℝ) ≤
          (upperExtremalScale β q : ℝ) + β * (upperExtremalScale β (q + 1) : ℝ) := by
        exact (Nat.cast_le.mpr hsub_union).trans (by push_cast; linarith)
      nlinarith
    · have hL_le_N : L ≤ N := Nat.le_of_not_gt hcase
      have hinter_eq : upperExtremalBlock β (i + 1) ∩ Set.Icc 1 N = Set.Icc L N := by
        ext x
        simp only [Set.mem_inter_iff, mem_upperExtremalBlock_iff, Set.mem_Icc]
        exact ⟨fun ⟨⟨hxL, _⟩, _, hxN⟩ ↦ ⟨hxL, hxN⟩,
          fun ⟨hxL, hxN⟩ ↦ ⟨⟨hxL, hxN.trans hi1_ge⟩, h1_le_L.trans hxL, hxN⟩⟩
      rw [hinter_eq]
      have hunion_le : (Bi ∪ Set.Icc L N).ncard ≤ Bi.ncard + (Set.Icc L N).ncard :=
        Set.ncard_union_le Bi (Set.Icc L N)
      have hBi_le : (Bi.ncard : ℝ) ≤ (upperExtremalScale β i : ℝ) :=
        Nat.cast_le.mpr (ncard_biUnion_upperExtremalBlock_le hβ1 i)
      have hIcc_le : ((Set.Icc L N).ncard : ℝ) ≤ β * (N : ℝ) := by
        rw [ncard_Icc_cast_eq hL_le_N]
        have hL_ge : (1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1 ≤ (L : ℝ) := Nat.le_ceil _
        have hN_le_f : (N : ℝ) ≤ (upperExtremalScale β (i + 1) : ℝ) := by exact_mod_cast hi1_ge
        nlinarith
      have hfi_sq : (upperExtremalScale β i : ℝ) ≤ Real.sqrt ((2 / (1 - β)) * (N : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        have hsq_nat : (upperExtremalScale β i : ℝ) ^ 2 ≤
            2 * (upperExtremalScale β (i + 1) : ℝ) := by
          rw [upperExtremalScale_succ]; exact_mod_cast sq_le_two_mul_two_pow _
        have hL_ge : (1 - β) * (upperExtremalScale β (i + 1) : ℝ) ≤ (L : ℝ) := by
          linarith [Nat.le_ceil ((1 - β) * (upperExtremalScale β (i + 1) : ℝ) + 1)]
        have hL_le_Nr : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL_le_N
        have hf_le_div : (upperExtremalScale β (i + 1) : ℝ) ≤ (1 / (1 - β)) * (N : ℝ) := by
          rw [one_div_mul_eq_div, le_div_iff₀ h1mβ]; linarith
        calc (upperExtremalScale β i : ℝ) ^ 2
            ≤ 2 * (upperExtremalScale β (i + 1) : ℝ) := hsq_nat
          _ ≤ 2 * ((1 / (1 - β)) * (N : ℝ)) := by linarith
          _ = (2 / (1 - β)) * (N : ℝ) := by ring
      have htot : ((Bi ∪ Set.Icc L N).ncard : ℝ) ≤ (Bi.ncard : ℝ) + ((Set.Icc L N).ncard : ℝ) := by
        exact_mod_cast hunion_le
      linarith
  calc (prefixCardIcc (upperExtremalSet β) N : ℝ) / (N : ℝ)
      ≤ (β * (N : ℝ) + Real.sqrt ((2 / (1 - β)) * (N : ℝ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcard_le hN_pos.le
    _ = β + Real.sqrt (2 / (1 - β)) * ((1 : ℝ) / Real.sqrt (N : ℝ)) := by
        rw [add_div, mul_div_cancel_right₀ _ hN_pos.ne',
          sqrt_mul_natCast_div_eq (by positivity) hN1]

/-- For $0 < \beta < 1$, the tower-exponential block set `upperExtremalSet β` has upper natural
density equal to $\beta$. -/
theorem upperNaturalDensity_upperExtremalSet {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Dynamics.upperNaturalDensity (upperExtremalSet β) = β := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hmono := strictMono_upperExtremalScale β
  apply le_antisymm
  · let u : ℕ → ℝ := fun N ↦ β + Real.sqrt (2 / (1 - β)) * ((1 : ℝ) / Real.sqrt (N : ℝ))
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds β) := by
      have hmul : Filter.Tendsto
          (fun N : ℕ ↦ Real.sqrt (2 / (1 - β)) * ((1 : ℝ) / Real.sqrt (N : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_one_div_sqrt_nat.const_mul (Real.sqrt (2 / (1 - β)))
      simpa only [u, add_zero] using tendsto_const_nhds.add hmul
    exact upperNaturalDensity_le_of_eventually_le_limsup hu_lim.isBoundedUnder_le
      hu_lim.limsup_eq.le (upperExtremalSet_prefixCardIcc_le_eventually hβ0 hβ1)
  · let seq : ℕ → ℕ := fun k ↦ upperExtremalScale β (k + 1)
    have hseq_mono : StrictMono seq :=
      hmono.comp (strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_succ_self _)
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop Filter.atTop := hseq_mono.tendsto_atTop
    let v : ℕ → ℝ := fun k ↦ β - 1 / (seq k : ℝ)
    have hv_lim : Filter.Tendsto v Filter.atTop (nhds β) := by
      have hdiv : Filter.Tendsto (fun k ↦ (1 : ℝ) / (seq k : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hseq_tendsto)
      simpa only [v, sub_zero] using tendsto_const_nhds.sub hdiv
    have hev : ∀ k : ℕ,
        v k ≤ (prefixCardIcc (upperExtremalSet β) (seq k) : ℝ) / (seq k : ℝ) := by
      intro k
      have hseq_pos : 0 < seq k := Nat.zero_lt_of_lt (two_le_upperExtremalScale hβ0 hβ1 (k + 1))
      have hseq_pos_r : (0 : ℝ) < (seq k : ℝ) := Nat.cast_pos.mpr hseq_pos
      have hceil_le : ⌈(1 - β) * (seq k : ℝ) + 1⌉₊ ≤ seq k :=
        ceil_le_upperExtremalScale hβ0 (k + 1)
      have h1_le_ceil : 1 ≤ ⌈(1 - β) * (seq k : ℝ) + 1⌉₊ := Nat.ceil_pos.mpr (by positivity)
      have hsub : upperExtremalBlock β (k + 1) ⊆ upperExtremalSet β ∩ Set.Icc 1 (seq k) := by
        intro x hx
        obtain ⟨hx_lo, hx_hi⟩ := mem_upperExtremalBlock_iff.mp hx
        exact ⟨subset_upperExtremalSet β (k + 1) hx, h1_le_ceil.trans hx_lo, hx_hi⟩
      have hcard_ge : β * (seq k : ℝ) - 1 ≤
          (prefixCardIcc (upperExtremalSet β) (seq k) : ℝ) := by
        rw [prefixCardIcc_def]
        have hnc : ((upperExtremalBlock β (k + 1)).ncard : ℝ) ≤
            ((upperExtremalSet β ∩ Set.Icc 1 (seq k)).ncard : ℝ) :=
          Nat.cast_le.mpr (Set.ncard_le_ncard hsub ((Set.finite_Icc 1 (seq k)).inter_of_right _))
        rw [upperExtremalBlock_def, ncard_Icc_cast_eq hceil_le] at hnc
        have hceil_lt : (⌈(1 - β) * (seq k : ℝ) + 1⌉₊ : ℝ) <
            (1 - β) * (seq k : ℝ) + 2 := by
          linarith [Nat.ceil_lt_add_one (show 0 ≤ (1 - β) * (seq k : ℝ) + 1 by positivity)]
        linarith
      calc v k = (β * (seq k : ℝ) - 1) / (seq k : ℝ) := by
            dsimp only [v]; field_simp [hseq_pos_r.ne']
        _ ≤ (prefixCardIcc (upperExtremalSet β) (seq k) : ℝ) / (seq k : ℝ) :=
            div_le_div_of_nonneg_right hcard_ge hseq_pos_r.le
    refine le_upperNaturalDensity_of_le_liminf_subseq_Icc hseq_tendsto ?_
    calc β = Filter.liminf v Filter.atTop := hv_lim.liminf_eq.symm
      _ ≤ Filter.liminf
            (fun k ↦ (prefixCardIcc (upperExtremalSet β) (seq k) : ℝ) / (seq k : ℝ))
            Filter.atTop :=
          Filter.liminf_le_liminf (Filter.Eventually.of_forall hev) hv_lim.isBoundedUnder_ge
            (isCoboundedUnder_ge_prefixCardIcc_div_comp _ seq)

end UpperExtremalDensity

/-! ### 3. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness for both extremal constructions:
1. At $\alpha = 1 / 2$ and $n_0 = 3$, `lowerExtremalSet (1 / 2) 3` consists of positive integers,
   has set gcd $1$, and attains lower asymptotic density $1 / 2$.
2. At $\beta = 1 / 4 \le 1 / 2$, `upperExtremalSet (1 / 4)` consists of positive integers, has
   set gcd $1$, attains upper natural density $1 / 4$, and has separated initial blocks. -/
theorem extremalSets_nonvacuity_witness :
    ((∀ a ∈ lowerExtremalSet (1 / 2) 3, 1 ≤ a) ∧
      Nat.setGcd (lowerExtremalSet (1 / 2) 3) = 1 ∧
      ProbabilityTheory.lowerAsymptoticDensity (lowerExtremalSet (1 / 2) 3) = 1 / 2) ∧
    ((∀ a ∈ upperExtremalSet (1 / 4), 1 ≤ a) ∧
      Nat.setGcd (upperExtremalSet (1 / 4)) = 1 ∧
      Dynamics.upperNaturalDensity (upperExtremalSet (1 / 4)) = 1 / 4 ∧
      Disjoint (⋃ t ∈ Finset.range 1, upperExtremalBlock (1 / 4) t)
        (upperExtremalBlock (1 / 4) 1)) := by
  refine ⟨?_, ?_⟩
  · exact ⟨fun a ha ↦ pos_of_mem_lowerExtremalSet (by decide) ha,
      setGcd_lowerExtremalSet (by norm_num) (by norm_num),
      lowerAsymptoticDensity_lowerExtremalSet (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨fun a ha ↦ pos_of_mem_upperExtremalSet (by norm_num) ha,
      setGcd_upperExtremalSet (by norm_num) (by norm_num),
      upperNaturalDensity_upperExtremalSet (by norm_num) (by norm_num),
      disjoint_biUnion_upperExtremalBlock_of_lt_ceil (by norm_num)
        (upperExtremalScale_lt_ceil_succ_of_le_half (by norm_num) 0)⟩

end NonVacuity

end Papers.arxiv_2104_02692
